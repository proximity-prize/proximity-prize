import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.P6Local74
set_option Elab.async false
set_option linter.all false
local infixl:65 " ~ " => Int.Internal.Linear.Expr.add
open ProximityPrize.SubmissionBinaryLower (rL8)
noncomputable section
section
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
private noncomputable abbrev s := Gap74.Tree.s
private noncomputable abbrev d := Gap74.Tree.d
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
private theorem bk {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) -> False) (r:known c (follow g i true) -> False) (h:known c g):False :=
 (choose h i).elim l r
private def bKA:=tree85 d (rL8 [JA,JB,JC,JD,JE,JF,JG,JH,JI] JA).get (rL8 [((fun t=>jU (t%268435456) (t >>> 28))),(ubA),(uH0),(uHF),(uG),(uAz),(uDF),(uDG),(uFe),(uC8),(uSc),(s 4 13 24),(uBW),(uJ0),(uAf),(uB),(uAu),(uWY),(uAR),(uGc),(uJK),(uKo),(uE3),(uJe),(uBX),(s 4 13 22),(s 4 11 20),(uAI),(uDQ),(uWU),(uGy),(uXx),(uXe),(uBz),(uLv),(uMg),(uGz),(uJ1),(uJs),(uGK),(uHB),(uDM),(uIc),(uDP),(uQK),(uZo),(uTN),(uGM),(uB3),(uAO),(uHo),(uXF),(uMu),(uMP),(uJq),(uOS),(uDO),(uFu),(uOb),(uLQ),(ua8),(uJX),(uTe),(uKl),(uMp),(uQh),(uYb),(uEA),(uIq),(uT9),(uEy),(uMO),(uOA),(uMy),(s 3 14 23),(uFm),(s 4 12 24),(uDq),(uAT),(s 3 8 27)] ((fun t=>jU (t%268435456) (t >>> 28)))).get ((fun t=>jU (t%268435456) (t >>> 28))) 8 4 7
theorem uCnc {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36:ℤ}
 (r0:weu x27 x10)
 (r1:wdV x27 x10)
 (r2:wdf x28 x10)
 (r3:wuj x28 x32 x27)
 (r4:wqZ x28 x10 x32 x27)
 (r5:0<=x29)
 (r6:wiO x29 x32 x10 x8)
 (r7:bZx x29 x32 x10 x8)
 (r8:weu x29 x20)
 (r9:wdV x29 x20)
 (r10:we7 x8 x11)
 (r11:web x8 x11)
 (r12:weQ x22 x35 x12)
 (r13:we7 x5 x13)
 (r14:we7 x4 x14)
 (r15:we7 x7 x15)
 (r16:qna x22 x35 x16)
 (r17:we7 x14 x17)
 (r18:web x14 x17)
 (r19:we7 x13 x18)
 (r20:web x13 x18)
 (r21:we7 x15 x19)
 (r22:web x15 x19)
 (r23:0<=x8)
 (r24:0<=x24)
 (r25:wnY x8 x24 x30 x34)
 (r26:wik x8 x24 x30 x34)
 (r27:weQ x32 x30 x22)
 (r28:wed x32 x30 x22)
 (r29:0<=x27)
 (r30:wdV x27 x32)
 (r31:wgw x10 x25)
 (r32:wgY x34)
 (r33:0<=x36)
 (r34:who x30 x9 x0)
 (r35:wiS x30 x9 x0)
 (r36:weQ x1 x9 x23)
 (r37:wed x1 x9 x23)
 (r38:ww0 x32 x27 x10 x8 x2)
 (r39:wed x28 x8 x2)
 (r40:whN x30 x22 x8 x2 x20 x1)
 (r41:0<=x22)
 (r42:0<=x31)
 (r43:0<=x3+x25)
 (r44:wh8 x22 x35)
 (r45:wnn x5 x25 x8 x2)
 (r46:wqo x5 x25 x8 x2)
 (r47:wlJ x6 x30 x22 x26 x8 x2)
 (r48:wmP x6 x30 x22 x26 x8 x2)
 (r49:wki x4 x30 x22 x3 x8 x2)
 (r50:wk9 x4 x30 x22 x3 x8 x2)
 (r51:wj1 x7 x30 x22 x35 x8 x2)
 (r52:zbh x7 x30 x22 x35 x8 x2)
 (r53:wh8 x5 x6)
 (r54:wfS x6 x4 x7)
 (r55:wdH x22 x23)
 (r56:wdf x22 x23)
 (r57:wdH x34 x0)
 (r58:wdf x34 x0)
 (r59:zjT x26 x31 x30)
 (r60:wdH x35 x36)
 (r61:wdf x35 x36)
 (r62:zN2 x25 x31 x8 x9 x30 x11)
 (r63:wed x22 x35 x12)
 (r64:wdV x5 x13)
 (r65:wdV x4 x14)
 (r66:wdV x7 x15)
 (r67:zAf x16 x33)
 (r68:wpb x14 x17 x21)
 (r69:jOj x18 x21 x14 x19)
 (r70:0<=10*x25+(-7)*x26+(-1)*x31+2*x8+9*x9+(-7)*x30+4*x11+10*x35+5*x33)
 (r71:0<=3*x25+(-1)*x26+(-3)*x31+(-1)*x8+2*x9+6*x11+6*x35+3*x33)
 (r72:0<=9*x25+(-6)*x26+(-2)*x31+5*x8+25*x9+(-14)*x30+4*x11+27*x35+3*x33+4*x21)
 (r73:0<=23*x25+(-17)*x26+14*x8+90*x9+(-51)*x30+14*x11+161*x35+10*x33)
 (r74:xPe x8 x24 x30 x35 x22)
 (r75:(0<=x22+(-1)*x35\/0<=4*x22+(-1)*x8+(-1)*x24+2*x30))
 (r76:0<=-1+(-1)*x25+x26+(-2)*x9+x30+(-2)*x11+(-2)*x35+(-1)*x33+(-1)*x21)
 (r77:bZa x0)
 (r78:wn7 x14 x17)
 (r79:wn7 x13 x18)
 (r80:bZV x18)
 (r81:bZa x20)
 (r82:Fah x22 x35 x16)
 (r83:bZV x16)
 (r84:(0<=-1+(-1)*x22+x35+4*x16\/0<=x22+(-1)*x35+(-4)*x16))
 (r85:bZV x11)
 (r86:bZV x12)
 (r87:bZa x19)
 (r88:wn7 x15 x19)
 (r89:wwj x17)
 (r90:bZV x15)
 (r91:zmD x18)
 (r92:bZV x19)
 (r93:zMg x17)
 (r94:zmD x15)
 (r95:qwK x18)
 (r96:Feb x22 x35 x16)
 (r97:zMg x15)
 (r98:(0<=-1+(-1)*x2+(-1)*x7+(-1)*x8+x12+x15+(-1)*x18+(-1)*x20+x22+x30+x35\/0<=x2+x7+x8+(-1)*x12+(-1)*x15+x18+x20+(-1)*x22+(-1)*x30+(-1)*x35))
 (r99:wgM x12)
 (r100:wgM x19)
 (r101:bZa x16)
 (r102:wv9 x18)
 (r103:wj2 x12)
 (r104:wj2 x19)
 (r105:wgM x16)
 (r106:zdd x27 x10)
 (r107:bZV x17)
 (r108:zPc x10)
 (r109:zPc x13)
 (r110:zuQ x15)
 (r111:Fba x5)
 (r112:(0<=-41+(-1)*x3\/0<=40+x3))
 (r113:(0<=61+(-1)*x26\/0<=-62+x26))
 (r114:VFy x25)
 (r115:zuQ x21)
 (r116:zM3 x10)
 (r117:zM3 x1)
 (r118:zoZ x22)
 (r119:zRl x13)
 (r120:jK3 x27)
 (r121:qa8 x23)
 (r122:zHt x18)
 (r123:xip x31)
 (r124:(0<=56+(-1)*x5\/0<=-57+x5))
 (r125:(0<=-29+(-1)*x28\/0<=28+x28))
 (r126:VAu x2)
 (r127:zeo x10 x32)
 (r128:VPP x25)
 (r129:zL7 x10)
 (r130:wqL x19)
 (r131:(0<=4+2*x11+(-1)*x12+(-1)*x14+x15+x25+(-1)*x26+x33+2*x35\/0<=-5+(-2)*x11+x12+x14+(-1)*x15+(-1)*x25+x26+(-1)*x33+(-2)*x35))
 (r132:(0<=(-1)*x22+x35+4*x16\/0<=-1+x22+(-1)*x35+(-4)*x16))
 (r133:wj2 x16)
 (r134:(0<=-1+(-1)*x2+(-1)*x6+(-1)*x8+(-1)*x9+x14+2*x16+(-1)*x19+x22+(-1)*x25+x26+x30+(-1)*x31+(-1)*x33+(-1)*x35\/0<=x2+x6+x8+x9+(-1)*x14+(-2)*x16+x19+(-1)*x22+x25+(-1)*x26+(-1)*x30+x31+x33+x35))
 (r135:wn7 x12 x16)
 (r136:zE4 x13)
 (r137:wqL x12)
 (r138:wv9 x19)
 (r139:wsR x12)
 (r140:(0<=-1+2*x2+x8+2*x11+x12+x15+x17+(-1)*x19+(-1)*x22+x25+(-1)*x31+x33+2*x35\/0<=(-2)*x2+(-1)*x8+(-2)*x11+(-1)*x12+(-1)*x15+(-1)*x17+x19+x22+(-1)*x25+x31+(-1)*x33+(-2)*x35))
 : False := by
 exact Gap74.uci (jYh x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36)
  (efBR (l (q (zMY~wfP))) (l (q (jVm~wgg))) (l (q VHB)) (l (q (jVz~jV3~jVm))) (l (o (q VRs) (q (jVu~jV5~jVX)))) znY (l (q (a (jVd~jV5~jVB) (v 8)))) (l (o zsT (q (jVw~jV3~jVD~jVA)))) (l (q (qzK~wlS))) (l jVij) qUr qfG (l (q (jVO~whJ~wgT))) FI3 Vxf VMS (l (q (xP4~wgN~zeU))) (l (q (jVK~wjq))) (l (q VQK)) (l (q (jVL~wjS))) (l (q (zxo~wkZ))) (l (q FHc)) Vay woe wyf (l (q (a (a (a (v 8) jVf) zay) whp))) (l (q (jVA~jVp~wsQ~wf0))) (l (q (jV3~jVy~wlj))) (l (q (jV5~jVa~woi))) zfE (l (q (jVm~zuN))) VZw Fla zP0 Xgb VGu (l (q (qvP~wk7))) (l (q (qgP~wmX))) (l (o (q (jV3~jVm~jVD)) (q (jV3~jVm~jVA~jV8)))) (l (q (a (a jVz (v 8)) jV7))) (l (q (a (a (a (a (jVy~jVb) (v 8)) (v 2)) jVS) (v 1)))) zcZ zjZ (l (q (a (v 3) jVv))) (l (o zrf zNv)) (l (q (wlU~jV9~wf8~wmr))) (l (q (wkw~jVv~wgA~wtK))) (l (q (wkI~jVy~wlj~jVV~wf8~wmr))) (l (q (wkC~jVa~woi~jVs~wgA~wtK))) (l (q (a (a (a (a (a (v 4) jVy) wlj) jVP) (v 8)) jV7))) (l (q (a (a (a (jVY~jVa~woi) (v 3)) jVA) jV8))) (l (q (a (a (a (a (a (v 7) jVy) jVb) whJ) (v 8)) (v 2)))) (l (q (jVF~jVa~jVO~wgN~jVA~jVH))) zxJ zlT (l (q (jVO~jVR))) (l (q (jVb~jVU))) (l (q (wf0~jVj))) (l (q (a whp (v 0)))) (l (q (jVs~zd3~jVy))) (l (q (wgN~whF))) (l (q (whJ~wgG))) (l (q (a (a (a (a (a (m 15 jVv) (m (-20) jVt)) wf8) zy3) wsQ) wgh))) (l (q (jVb~wgN~wgF))) VGX XbA VPM (l (q (zlh~jV0))) (l (q (jVK~wjq~jVW))) (l (o (q (wjS~jVW~jVK)) (q (wj6~jVW~jVK)))) (l (q (a (a (a (a (a (a (a (a (m 10 jVv) (m (-7) jVV)) jV1) wf8) xTJ) (m (-7) jVa)) zsX) (m 10 wgN)) (m 5 jV0)))) (l (q (a (a (xMp~jVs~VhU~jVA~jV6~qfk) (m 6 wgN)) xNR))) (l (q (a (a (a (a (a (a (a (a (a (m 9 jVv) jrF) zib) (m 5 (v 8))) (m 25 (v 9))) (m (-14) jVa)) zsX) (m 27 wgN)) xNR) zYK))) (l (q (a (a (a (a (a (a (a (m 23 jVv) (m (-17) jVV)) (m 14 (v 8))) (m 90 (v 9))) (m (-51) jVa)) jC2) (m 161 wgN)) (m 10 jV0)))) (l (o (q (a (jVA~jVp~wsQ) (m 4 wgN))) (q (jVb~wgN)))) (l (o (q (jVO~whJ)) (q (zKW~jVA~jVp~wsQ)))) (l (q (qov~jVV~wgb~jVa~wf1~zHS~jV4~jVx))) zMV (l (o (q (jVq~wkN)) (q (qp4~wjq)))) (l (o (q (jVk~wkZ)) (q (zM5~wjS)))) qCf qSO (l (o (q (qEW~wgN~zeU)) (q (xmi~whJ~zlh)))) zSb (l (o (q (zzp~wgN~zeU)) (q (jVO~whJ~zlh)))) zh3 zre qGX (l (o (q (jVo~wj7)) (q (qIi~wj6)))) (l XnA) zHa (l (o (q FoE) (q XaX))) qHc (l (o (q (wmT~jVg)) (q (a (k 3) jVT)))) (l jVjs) (l jV5A) (l (o (q (xUY~wgN~zeU)) (q (xqB~whJ~zlh)))) (l jVrB) (l (o (q (zPx~jVF~jVA~jVI~jVM~jVn~jVl~jVO~jVa~wgN)) (q (a (a (a (a (a (a (a (a (a (v 2) (v 7)) (v 8)) jVN) jVo) jVZ) jVS) jVb) jVy) whJ)))) qMF (l jTa) zC6 (l (o (q (a (k 4) jVn)) (q (wpB~jVZ)))) xrZ (l Fx2) qza (l (o (q (qfH~wgg)) (q (jVX~wfP)))) qzX (l (o (q (zC5~jVD)) (q (zQa~jVB)))) (l jVsc) jVk5 (l (o (q (a (k 40) jVE)) (q (a jA7 (v 5))))) (l (o (q (jA7~jVP)) (q (a (k 40) (v 3))))) (l jVwT) (l (o (q (a (k 42) jV9)) (q (jjH~jVv)))) (l (o (q (a (k 9) jVx)) (q (zr0~jVW)))) (l (o (q (zG4~jVD)) (q (zVA~jVB)))) (l (o (q (zG4~jVe)) (q (a zVA (v 1))))) jVhN jVpN (l (o (q (a (k 49) jVm)) (q (xQJ~jVX)))) (l jVpu) (l jVpv) (l (o (q (a (k 41) jV1)) (q (qVw~jVt)))) (l (o (q (a (k 56) jVE)) (q (a (k (-57)) (v 5))))) (l (o (q (xEm~jVz)) (q (a (k 28) jVu)))) (l jVqz) (l (o (q (jVD~jV3)) (q (zss~jV5)))) (l (o (q (a (k 36) jV9)) (q (a (k (-37)) jVv)))) (l (o (q (a (k 17) jVD)) (q (qez~jVB)))) (l VP8) (l (o (q (a (a (a (a (a (a (a (a (k 4) wgh) jVN) jVq) jVM) jVv) jVs) jV0) zxy)) (q (wpB~wf1~jVI~jVK~jVo~jV9~jVV~jV4~zHS)))) (l (o (q (jVb~wgN~zeU)) (q (qf4~whJ~zlh)))) qTi (l (o (q (zPx~jVQ~jVA~jVC~jVK~wiR~jVi~jVO~jV9~jVV~jVa~jV1~jV4~whJ)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (v 2) (v 6)) (v 8)) (v 9)) jVq) wjk) jVh) jVb) jVv) jVs) jVy) jVt) jV0) wgN)))) (l (o (q (jVN~wiR)) (q (zCP~wjk)))) jVht (l VRm) (l jVq3) (l Vda) (l (o (q (a (a (a (a (a (a (a (a (a (a (a xIa (v 8)) wgh) jVI) jVM) jVT) jVi) jVb) jVv) jV1) jV0) zxy)) (q (jV8~jVA~wf1~jVN~jVo~jVg~jVh~jVO~jV9~jVt~jV4~zHS)))))
  (d 69 (d 44 (d 75 (bKA 0xd8a051038d53ca84a9fbe993e38be99ae6b317c32809c6953d309d82168ae23a70a58a03250b1908933992cf65307cabad890920453c2b6251112e821d89e2a794cfea187e7a373c40a273cdb841ea1c2388e82650cf4390ef0e6fcf97274dc91de2008e0aa1549a5358e659e7025a21690800cc868b07e0c1c912f12ca5925398ae594b2286fdc8b9521bb5af851cd0b89e0382a6a663ca2b5917ec1416aa704783c2503551611522a2268ad152292321f8d49ada7970801a98128070493094980a1080450063941054051288a723512890e81401120ceb0d03f6b6fba4394011010a86430a4e25eb6d20fa3bd226b6f4d6deb5b64d6d25caddbd224d7faaec15761b5b799389c24b5f0f69a15198074d0394d175c8509724f4101808f6624ea774b9c8e145a81f2177ecbbaac5e12624261e80e0a70d4a215408186c842d2624300602827468482444220205a7c1406ea6f3eb99986de639a1207d137be6a6d3cd974d49a388d3f3e66678700e03a4c15137af36898ef0b4121614807053ca080264ce4d0242f510aa4530801549e4a308181383c9d068425011198303a493093497222086a43f46f3261e94a5e1983ea74b5119201d0a9c18ca73232229da15025a78d22901cde8e6329a11bc1ec1e82e9bb03919a04cf39c26e7b327dcd94ccb994646071d95648c0301926e5672ecd055e2181e8a2b429a086857c78ee88f2eab2584196322df912f9f1dc82be0e534281d00e33) (bKA 0x2a9406c35279c99f9ea4179e2a419b4f08ba470cd479099838dca7bee3cbc934edc3731d4cde57f36b99dd070952662f1b862015e91722945e441f99a35e618faf11c5d3396127252a2400f7f50e64a91c0b22e289748cd96cc9ec1ad12f0e1397e2c8dcd39a0a232674f910ccd448f91ca3f4748c73ef81ba8488fd40785d9d96127252a2300e0839971cd8f066528f26a4804784f98009c593166d3c9010b4b77b2c668e0a3c392a1c713d43c544d4f481088af51038d8e3fcc5f8f3173650187f45ee7978f0b1867652fa5f45e85c45bc7b242c79e0795b26d52f92f79de43c973c22b94e5cd5a18f1e4dd80309e1dcd3a5b1f249d4991308ef1fca8a02a5e46494f1ee69d4a81551422513e2a98d9b21ac2cf17278f4e8908a1e1b50ea290364c2c4b9241457f219995726ae4d2e4a2e41143e8e6649e6643d487dc9940d9961ec252e3480f309b235db59c210a786e87264b939d901235ae490e68ac3baa55c92eb912e4138ce3d529f5483523cb93bd907dc9761cb242e3280e6c12bfa4afdd84084267300028d8434ae204489a8b66295e52bc92b912b05ebcc6866cc4f6cc02e8e578d84195e870d59a97188075620521106460144bab85f9ace30bcf5094c918c1105c9d104a21949115cc82382171e5320d1194ef0ec5115c170451124585023d608acaf1797c5f397099ed174bc5cf87aa8bc87c349be4d042ae0a7aec341dd68c431efe709cff3c7c63859b4c0306394c13e98edf1f4a7177b4cfef1fd4300c064bd06d5314c67771386f356c5e17b5f3cb826d89745d177079522e91c325ba20414b814faee1990eb8405889501c7f5d5e5f3d7abe72e133da2e978b9f0f551790f86937c9a0855c14f5d86a3baf18863dce139ffe78f8c70b3698060c729827d31dbe3e94e2ef699fde3fa860180c97a0daa6298ceee270de6af978bdf5f397099ec978bc5cf87aa8bc87c349be4d042ae0a7aec3319d808b08bc170bd3eb38d35094c918c1105c9d104a21949115cc82382171e5320d11953b1449704511245820c68785501d899813c53005e03984660370c3800c06608f01984cc31489e88cc2cc3199f1841cc7a93d018a4cdc270be69239)) (bKA 0x14caa36280d49a4a02048dfd80473e2664e0bf9821f97939a3c74d37171414527c5b9d01c8065c3b01d522302c9239028df6f37f5dc5cb0704aa6417e4308011dc584531688b22d2f28791ca3d99970801a9510807443f1a198600c4ac0fb8f01c650050942144141648e71c23955b14b0dcd735059039c98680564d1035119101c03736413208c84320430a65c6ee3711b9b205a2c84b120cf4a6cc7cd4d120c4b8c04554e04eaa240ee793f224cb9c749af86043a9b2edaabe4429371812da4e8da374f46a610e69fb4f60c79bac3f5d87063932621160a00485e13)) (d 85 JC (d 54 (d 92 (uDQ 0x5ffd7a6e57cbd75e49f5697ca5ccdf95e2d481052c5810befdbb) (d 53 (d 83 (uWU 0x2ced9659edc6d3ac02237326e62b19667259290b138521b9b58cb18da199764a37b) (jU 15047191 0x158fe3ff6675fe3a1ec77809f12b1e49d7c0324b8c4f09158f158ceb185632562358cfcf09376532826513eb192ae5f)) (d 81 (d 4 (uGy 0x2fd75f17c715f3e4706c2d554c5420547090c803134fb4828184) (d 44 (uDF 0xca4464216931218030141363424122351110183e) (d 38 (uXx 0x282f8afec8e8a0b4151818a82cc74fedc68f02828242470ebfe45a24702158b1811d0a68b1029894cfe3a25059e42b4b11) (d 83 (uAz 0x93108b050) (d 74 (d 98 (d 87 (uXe 0x17ead8e40e8d55d46d4061be54de8f91793a99ccaa68469efa2fa0b8f5f8f329f321381b017fd2f97a692fa2f8f2f97) (d 99 (uBz 0xbdf5ee8598912e96e144f10081c6f2c54f40011e77) (d 100 (jU 6427290 0x2b95e3f89a357ca51c9cdc1b5008a7883f5973563e66c599e7e0ab9d38b98) (d 101 (uAR 0x8055220c8c) (d 102 (uLv 0x19f967fee166ce867e7a000460c4cfe33a628e0967833a1991984bdc7c13193331c102605a2cf5cf4332336) (d 82 (bKA 0x13d0e4d18a8c01c7f86360db0fb9c6875929d3a275acc8d37877123c58070e64e1c36e328c7713f706c4cf1fd83b892f3a3703dff4ed3a46e3f1001620581be11b893ee30b246cc8c384fbac2cd6128ffe8d22b8d25f1061806178fc9f786991a6a34806a8d8d0d803b39a0d26a369b8de85421acf486166183626aefb9c6875929d3a275acd9e1dc48f1601c3993870db8ca31dc4fdc1b133c7f60ee12636302700e9fdf258f3b506394e09b562194e499a651fa49063f24430900e09c7f399e09926c213be47eb8c4dbc966c4e64a8a66423e80f3789172109398fdad9994cc7d2825e1e3af088510fc0cfa78519638d78f8da8f8be0791df2fc8f1bc1f2406f4649f23c0036c4f0745f1f9e4f8ea5ab0a2e78df6e6f7cd8e9508d27a33e1000660d1be5cef59823b858e3c293fd74d9d0b464fa569327d27c9c3c55d9f54ea749a2424e8fd27f43049f3f3a18bc24c4a584a01c6f06ebcdf3f4a84693d19f080033068df2e77acc11dc2c71df0f5f3a18989a7a9b2ca7a308e6e26253c9a47924679c7cd4cc49e2280813cfcc1cdc456fe00425cc3de9e7234f51e594f4626522713b535349441ce8f64fb070909e7e6761f36f02831faedbd89f3973d2e9135c9ae32bcd01ccc0795861c7d77a288d868d79bd6ad998e2264fa45c724fcb5b0f591f511c58195a187c9e3e24c2247d36643e8624f9f59d896d3c1178aaf93650b922989727d1c2c2814271d90424707e870113e9c544843859d9fe3cff3d8b8f671367eb17000a0967ee784de3c31721d539e33d26f99c3fe48f674ce7549f545a99be7f3cec5967dacd86d371bce05e138f63a7520de78d908f8c8fc8f787e24d78a19196db8316f8c4cec7c7ee4f341099771391cce8753b1dcf0793d1ecf87d0be2e878f0153ec9abf1d9147e2d07b20724869e50158d1c63793098472011fa23a434f0a092a3bf0401ac8e492100c63dfcedd3f1e32a7d9357e3b228fc5a0f640e490d3ca074732793698472011fa23a434fca086c38bc3f3febc32a70c8154f9d49914f904276187525da9cae25c2b7193d4d93647511413f1ae9769eca0a2bfff17f9397d5c0bf2e249971b82dbe6bf0b0d8acce1716fb2f80897f0442649060b92fe2c0be470a09ebb8f0f37df12a7f2727271a47170313671f0f23272107f24dce4e45c08001d17af27ca088b78dc326e8e2f3a4e2bd5b58b0b85818d919d768cb0232ccc4c0c2bc7f63b8310d8c88403ec1bd7e3ebf64d5f8ec8a3f1683d90392434f280b468e35bca648239008fd11d218d91dae092a3f0f2bdf12a7f27571a47170313672f23272107f24dce4e45c08001d17af27ca07e93b6058d0fc85a42394b00a6f84510f11e750ef7028518985a03be0d8687a385c9b4c7936a385832644f3b467011cd8b061e1fb1bf006eb3a8173f3e131ca1724532fd1c2c1a938ec8212387e870108bc993d206caf9c173688627cf44be91c6d1678e09e907d63da6593b0cbe7f9d866ab902af898eadc2c3547e8429051c008c7ac9f204aa7ae08f27c354fb26afc76451f8b41ec81c9b45e08e8c5471a79369b472011fa27a474f6a08ea3bc0fe9c354f64aa5f2435a25f2a3f14921a19973c27089cd321bd3d12191182fc317019a7ea0969f8df3733abb68d1d89a7d53ca94fa685f9b80b65de6297f304d3c31fdaecb64ed8dca7c9a6b10d9b841894e8ac038be17c4780a9f64d5f8ec8a3f1683c6e881c921a79409614702793c98472011fa23a434f0a0949b9a13f11037e7f7375271a48319c5b04d851507b0ec93274d6edd0885d150db388540506744faec9f120a497b300a28629180512e6f1be3cc843d1396e94539105fa074a497a43e744b4c4d474346f9fc8b74e4ea202124e638f0707fee668f0fcd9489f913637c2631e3c0518446eda3a47269e60e8e9e06de21a3e57) (bKA 0x359a0d27f3b148b42a31ecf27df9eb98858e5966a20b39a5a24745309ea450a8163ff5a0ef99e7a7a287428fa49b3c3b962499307cba196e1f863b8162a7929622a90e43a86010636342700e82ce8419180512f70bf1f42cc48974b70a2788040e3796289e80008f0ee0a2362c1980e3419eb685cb4b925d86e3a807403e323c4f8420f1f8760a2262a1a00f10ddcc39dfe79b0ff627fcd3494ff2343f1b704d97bc829fa40469b8c7fb5ec9b27361b9fe260c7d3041b37155f78923f2c106460144b9783aeb7d0b31225d2dc289e201038de58a27a00023c3b8288d8b06a03b47cb45cb4b925d8dc7500e80f8d1e4f8420f3f1d852f7b215))))))) (uMp 0x3f2f79b3cbe5ce9a7d44cb94fa38ed3e3e32e9679390c7a6473cf3f3599753ba26030dd3e4e707b7)) (uQh 0x3df3c6fced26cd9918345ecdcff06de3c00471fdbd83c76cf17b7f8a6cf4)))))) (bKA 0x716010941d9f5f9dba1d993b300a2de2766534fe9ccb7c7601a22d9cd9bb705b1b7475b47764d1ec5b70b725b25b11562f1d32f4a6725f5b767d583368cf8f989fed8af082817fed730685090da274a67b09110b498a1180a099211a1210a941c910884d0f8efe5c934c4ba6d4795022c89c784fa83e041873fa9e48085e43dffae4573ca62f05041cd9d1cca40a51cb615084d0b8a0b)))) (bKA 0x5c359fce821440e5309becd61f257fe1ddf402c09d993ff0561df93b0532657fd15ff55fd1ebfa29913a80afd2370c6e527ff932157f0afe55fcabf8872cd0c8dc038fd269d2655568b1d74cbd24224a487a2689d3cfd1524885c3b8aa056299349c62350b0949e3de61d044b641c0a7e0d30c4193bdc0230a9912c9a850f3140519a1a0e80722302c9239028dfa5a2c12b304b0b28370b50210b13c328112a331116522a2a503e140da7f12e9f23fb99c8679e6e8a3673318398592cce11333a27ac889b2911201896361b22c0c70a261d9413e77137e747e633a5739620049608c23736629a490ba69ea1486d66cda45988af09b39b04514536f19629b29b29b39b09b29b10a41a1f1a40743edac3ed7f44ffd3bbf00b04ec793ff0ac3be4ec559457fc2bff15ffabf9fafe15f9afeaac93a815f8f57e3971e5ccff21b57e95f90e5921b1c8074ccc6f53f0e2b0a0b49951199371281a9a2e9175151e29e914dca20446d45aab2bbe292210939a181400740a4220c8c0289721ce846122211a1a84f8368dacb4118e0878a22211a0a354894899121061819c100077efdecb8916cb79647acb288bd8e1846a9e1725ad5d14110be6f5331bf35e22b8c40db81f9008890080d509508aa0a90804388548b84b95b85f8df81418a885444899d5c72fbee5f26a7349fc617627326b8293be5806ca7e2c32db884cdb68fc1361930c9c07e72f44d75cb37ab7049c0218934323100ea04d46257c1e2e4fc5c4dfe747f7721df327927c4d1e25652b00b9a55a562389cb82849f8e024a8a5553edbf6e0938043126c646001d510c2ea37eb8df5e639f7f37ede4f047c17e8e332bd12e88f471ae0c6e5a2d8ed4cf4b2581d786b5a113a5f2c2a8fe8c0971efd6c08f639ce17b8e8f8866799bf2146d10723d4e519cad09202126032e2280e5e213b3e186191c8813b202c48708b24d2134846934ec26918b249bd0d246f49bdb223233c6910d2228caf2979ffbeb8763d5b653c31f965b63fea0012561c61d35c9d2e4eae4a3dc93ffeab90b0e8e1d5cb6f7dc925c821ab342c3000e5e74f9ef3d3f3cf00a2fc34ef4bd23cf78f7bd4f294fd2a8342a4d23cf74bf6cc39e822349e2fb764cd5a312ead5a52ee2ca8f752890912f66d7aa2216c8ebddf3f5c9b2bcc5f8a7a6ba267cf0aa0004a2821c3d7961747f7bfd42546aae00b2a4ba4ac2ab15c7562c57752e1446e33))))
  ⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩⟩,⟨⟨⟨r26,r27⟩,⟨r28,r29⟩⟩,⟨⟨r30,r31⟩,⟨r32,⟨r33,r34⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r35,r36⟩,⟨r37,r38⟩⟩,⟨⟨r39,r40⟩,⟨r41,r42⟩⟩⟩,⟨⟨⟨r43,r44⟩,⟨r45,r46⟩⟩,⟨⟨r47,r48⟩,⟨r49,⟨r50,r51⟩⟩⟩⟩⟩,⟨⟨⟨⟨r52,r53⟩,⟨r54,r55⟩⟩,⟨⟨r56,r57⟩,⟨r58,⟨r59,r60⟩⟩⟩⟩,⟨⟨⟨r61,r62⟩,⟨r63,r64⟩⟩,⟨⟨r65,r66⟩,⟨r67,⟨r68,r69⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r70,r71⟩,⟨r72,r73⟩⟩,⟨⟨r74,r75⟩,⟨r76,r77⟩⟩⟩,⟨⟨⟨r78,r79⟩,⟨r80,r81⟩⟩,⟨⟨r82,r83⟩,⟨r84,⟨r85,r86⟩⟩⟩⟩⟩,⟨⟨⟨⟨r87,r88⟩,⟨r89,r90⟩⟩,⟨⟨r91,r92⟩,⟨r93,⟨r94,r95⟩⟩⟩⟩,⟨⟨⟨r96,r97⟩,⟨r98,r99⟩⟩,⟨⟨r100,r101⟩,⟨r102,⟨r103,r104⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r105,r106⟩,⟨r107,r108⟩⟩,⟨⟨r109,r110⟩,⟨r111,⟨r112,r113⟩⟩⟩⟩,⟨⟨⟨r114,r115⟩,⟨r116,r117⟩⟩,⟨⟨r118,r119⟩,⟨r120,⟨r121,r122⟩⟩⟩⟩⟩,⟨⟨⟨⟨r123,r124⟩,⟨r125,r126⟩⟩,⟨⟨r127,r128⟩,⟨r129,⟨r130,r131⟩⟩⟩⟩,⟨⟨⟨r132,r133⟩,⟨r134,r135⟩⟩,⟨⟨r136,r137⟩,⟨r138,⟨r139,r140⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKB:=tree85 d (rL8 [JJ,JK,JL,JM,JN,JO,JP,JQ,JR,JS,JT,JU,JV,JW,JX,JY,Ja,Jb,Jc,JZ] JJ).get (rL8 [(uBa),(uL),(uI),((fun t=>jU (t%268435456) (t >>> 28))),(uaH),(uFc),(uM4),(uEK),(uGw),(uEO),(uZm),(uIk),(uM5),(uEx),(uSY),(uEi),(uVG),(uGx),(uDq),(uAz),(uMi),(uYa),(s 4 7 21),(uIf),(uSP),(s 3 8 24),(uER),(uRG),(uK0),(ubA),(uCP),(uDe),(uRW),(uPK),(uFG),(uGc),(uEt),(uP8),(uC6),(uX8),(uFE),(uAR),(uIS),(uEe),(uBR),(uVv),(uAO),(uE),(uBB),(uGo),(uB2),(uII),(s 6 8 14),(uGz),(uSe),(uVq),(uCK),(uGs),(uKV),(s 6 9 16),(uB1),(uYR),(uBn),(uHz),(uVb),(uB),(uY7),(uSp),(uL0),(uMP),(uRu),(uCE),(uVN),(uSf),(uQD),(uVc),(uBl),(uFL),(s 8 10 5),(uA1),(uFO),(uUD),(uAB),(uEy),(uUQ),(uC7),(uMy),(uFT),(uFD)] (uBa)).get (uBa) 8 5 7
theorem uCnd {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38:ℤ}
 (r0:weu x28 x10)
 (r1:wdV x28 x10)
 (r2:0<=x29)
 (r3:wpb x29 x28 x34)
 (r4:wk6 x29 x28 x34)
 (r5:0<=x30)
 (r6:wiO x30 x34 x10 x8)
 (r7:bZx x30 x34 x10 x8)
 (r8:weu x30 x21)
 (r9:wpJ x23 x31)
 (r10:wqA x23 x31)
 (r11:we7 x8 x11)
 (r12:web x8 x11)
 (r13:weQ x23 x37 x12)
 (r14:we7 x5 x13)
 (r15:we7 x4 x14)
 (r16:we7 x7 x15)
 (r17:wwy x2 x3 x16)
 (r18:qna x23 x37 x17)
 (r19:web x14 x18)
 (r20:we7 x13 x19)
 (r21:web x13 x19)
 (r22:we7 x15 x20)
 (r23:web x15 x20)
 (r24:0<=x8)
 (r25:0<=x25)
 (r26:wik x8 x25 x32 x36)
 (r27:weQ x34 x32 x23)
 (r28:wed x34 x32 x23)
 (r29:0<=x28)
 (r30:wdV x28 x34)
 (r31:wgw x10 x26)
 (r32:wdf x27 x29)
 (r33:wgY x36)
 (r34:0<=x38)
 (r35:who x32 x9 x0)
 (r36:wiS x32 x9 x0)
 (r37:weQ x1 x9 x24)
 (r38:wed x1 x9 x24)
 (r39:ww0 x34 x28 x10 x8 x2)
 (r40:whN x32 x23 x8 x2 x21 x1)
 (r41:0<=x23)
 (r42:wdH x36 x31)
 (r43:wdf x36 x31)
 (r44:0<=x33)
 (r45:0<=x3+x26)
 (r46:wh8 x23 x37)
 (r47:wnn x5 x26 x8 x2)
 (r48:wqo x5 x26 x8 x2)
 (r49:wlJ x6 x32 x23 x27 x8 x2)
 (r50:wmP x6 x32 x23 x27 x8 x2)
 (r51:wki x4 x32 x23 x3 x8 x2)
 (r52:wk9 x4 x32 x23 x3 x8 x2)
 (r53:wj1 x7 x32 x23 x37 x8 x2)
 (r54:zbh x7 x32 x23 x37 x8 x2)
 (r55:wjW x6 x5)
 (r56:wh8 x5 x6)
 (r57:wfS x6 x4 x7)
 (r58:wdH x23 x24)
 (r59:wdf x23 x24)
 (r60:wdH x36 x0)
 (r61:wdf x36 x0)
 (r62:zjT x27 x33 x32)
 (r63:zRG x33 x27 x32)
 (r64:wdH x37 x38)
 (r65:wdf x37 x38)
 (r66:wed x23 x37 x12)
 (r67:wdV x5 x13)
 (r68:wdV x4 x14)
 (r69:wdV x7 x15)
 (r70:zfY x2 x3 x16)
 (r71:zAf x17 x35)
 (r72:wpb x14 x18 x22)
 (r73:jOj x19 x22 x14 x20)
 (r74:0<=3*x26+(-1)*x27+(-3)*x33+(-1)*x8+2*x9+6*x11+6*x37+3*x35)
 (r75:0<=9*x26+(-6)*x27+(-2)*x33+5*x8+25*x9+(-14)*x32+4*x11+27*x37+3*x35+4*x22)
 (r76:0<=23*x26+(-17)*x27+14*x8+90*x9+(-51)*x32+14*x11+161*x37+10*x35)
 (r77:0<=-1+(-1)*x26+x27+(-2)*x9+x32+(-2)*x11+(-2)*x37+(-1)*x35+(-1)*x22)
 (r78:bZa x12)
 (r79:wn7 x13 x19)
 (r80:bZV x19)
 (r81:bZV x18)
 (r82:bZV x17)
 (r83:bZV x11)
 (r84:bZV x12)
 (r85:bZa x15)
 (r86:bZa x16)
 (r87:zmD x18)
 (r88:wwj x17)
 (r89:bZV x20)
 (r90:wwj x15)
 (r91:zMg x19)
 (r92:wgM x16)
 (r93:qwK x18)
 (r94:wwj x20)
 (r95:wn7 x15 x20)
 (r96:qSY x19)
 (r97:(0<=(-2)*x2+(-1)*x5+(-1)*x8+2*x16+x19\/0<=-1+2*x2+x5+x8+(-2)*x16+(-1)*x19))
 (r98:zdd x14 x18)
 (r99:wj2 x10)
 (r100:wwj x21)
 (r101:wqL x1)
 (r102:zdd x28 x10)
 (r103:bZa x20)
 (r104:wn7 x8 x11)
 (r105:wgM x12)
 (r106:bZa x17)
 (r107:Fah x23 x37 x17)
 (r108:wsR x15)
 (r109:wv9 x16)
 (r110:zvJ x19)
 (r111:zHt x10)
 (r112:(0<=-6+(-1)*x14+2*x18\/0<=5+x14+(-2)*x18))
 (r113:bZV x32)
 (r114:bZV x9)
 (r115:bZa x21)
 (r116:bZa x11)
 (r117:zE4 x13)
 (r118:wqL x18)
 (r119:zE4 x1)
 (r120:wgM x11)
 (r121:wv9 x35)
 (r122:xuV x2)
 (r123:wqL x20)
 (r124:wv9 x12)
 (r125:zh1 x16)
 (r126:jtG x28)
 (r127:zNj x7)
 (r128:zoZ x19)
 (r129:(0<=-48+(-1)*x3\/0<=47+x3))
 (r130:zRl x34)
 (r131:zRl x13)
 (r132:zoZ x22)
 (r133:wj2 x17)
 (r134:Feb x23 x37 x17)
 (r135:xqn x13)
 (r136:FCX x27)
 (r137:FXp x5)
 (r138:zE4 x23)
 (r139:(0<=-8+(-1)*x12+x23\/0<=7+x12+(-1)*x23))
 (r140:(0<=-5+(-1)*x12+(-1)*x17+x23\/0<=4+x12+x17+(-1)*x23))
 (r141:znd x20)
 (r142:VYv x13)
 (r143:(0<=116+(-1)*x29\/0<=-117+x29))
 (r144:qVE x24)
 (r145:(0<=-16+(-1)*x17+x23\/0<=15+x17+(-1)*x23))
 (r146:VNt x26)
 (r147:VwS x33)
 (r148:VFy x13)
 (r149:jtG x10)
 (r150:zNj x15)
 (r151:(0<=-11+x20\/0<=10+(-1)*x20))
 (r152:zoZ x12)
 (r153:bZa x25)
 (r154:(0<=-7+(-1)*x12+(-1)*x17+x23+(-1)*x37\/0<=6+x12+x17+(-1)*x23+x37))
 (r155:qa8 x20)
 (r156:zHt x12)
 (r157:(0<=-8+(-1)*x12+(-1)*x17+x23+(-1)*x37\/0<=7+x12+x17+(-1)*x23+x37))
 (r158:zE4 x20)
 (r159:(0<=2+(-2)*x17+(-1)*x18+x20+x23+(-1)*x28+x33+(-1)*x37\/0<=-3+2*x17+x18+(-1)*x20+(-1)*x23+x28+(-1)*x33+x37))
 (r160:Xfl x12 x17)
 (r161:zM8 x12)
 (r162:FXY x13)
 (r163:FXY x1)
 (r164:qTt x35)
 (r165:zRl x16)
 (r166:(0<=-135+(-1)*x3\/0<=134+x3))
 (r167:(0<=-35+(-1)*x2\/0<=34+x2))
 (r168:qeH x20)
 (r169:znd x17)
 (r170:VYv x19)
 (r171:(0<=77+(-1)*x7\/0<=-78+x7))
 (r172:qVE x12)
 (r173:(0<=-11+(-1)*x12+(-1)*x17+x23+(-1)*x37\/0<=10+x12+x17+(-1)*x23+x37))
 (r174:qoD x20)
 (r175:zNj x12)
 (r176:(0<=-12+(-1)*x12+(-1)*x17+x23+(-1)*x37\/0<=11+x12+x17+(-1)*x23+x37))
 (r177:zM3 x20)
 (r178:(0<=94+(-1)*x13\/0<=-95+x13))
 (r179:(0<=95+(-1)*x34\/0<=-96+x34))
 (r180:(0<=143+(-1)*x33\/0<=-144+x33))
 (r181:Ffx x22)
 (r182:(0<=-24+(-1)*x20+x22\/0<=23+x20+(-1)*x22))
 (r183:zRl x12)
 (r184:zRl x20)
 (r185:qro x12)
 (r186:(0<=-14+(-1)*x12+(-1)*x17+x23+(-1)*x37\/0<=13+x12+x17+(-1)*x23+x37))
 (r187:(0<=108+(-1)*x13\/0<=-109+x13))
 (r188:(0<=326+(-1)*x27\/0<=-327+x27))
 (r189:(0<=218+(-1)*x5\/0<=-219+x5))
 (r190:(0<=54+(-1)*x24\/0<=-55+x24))
 (r191:(0<=-28+(-1)*x12+x23\/0<=27+x12+(-1)*x23))
 (r192:(0<=-15+(-1)*x12+(-1)*x17+x23\/0<=14+x12+x17+(-1)*x23))
 (r193:xqn x20)
 (r194:qT1 x12)
 (r195:(0<=-16+(-1)*x12+(-1)*x17+x23+(-1)*x37\/0<=15+x12+x17+(-1)*x23+x37))
 (r196:qTt x20)
 (r197:xAk x12)
 (r198:zM8 x17)
 (r199:(0<=132+(-1)*x13\/0<=-133+x13))
 (r200:(0<=398+(-1)*x29\/0<=-399+x29))
 (r201:(0<=66+(-1)*x23\/0<=-67+x23))
 (r202:(0<=-34+(-1)*x12+x23\/0<=33+x12+(-1)*x23))
 (r203:(0<=-18+(-1)*x12+(-1)*x17+x23\/0<=17+x12+x17+(-1)*x23))
 (r204:xrk x20)
 (r205:xAH x12)
 (r206:(0<=-19+(-1)*x12+(-1)*x17+x23+(-1)*x37\/0<=18+x12+x17+(-1)*x23+x37))
 (r207:VPP x20)
 (r208:jiH x12)
 (r209:(0<=-20+(-1)*x12+(-1)*x17+x23+(-1)*x37\/0<=19+x12+x17+(-1)*x23+x37))
 (r210:VYv x20)
 (r211:jXk x12)
 (r212:(0<=-21+(-1)*x12+(-1)*x17+x23+(-1)*x37\/0<=20+x12+x17+(-1)*x23+x37))
 (r213:(0<=164+(-1)*x13\/0<=-165+x13))
 (r214:(0<=165+(-1)*x10\/0<=-166+x10))
 (r215:(0<=82+(-1)*x15\/0<=-83+x15))
 (r216:xip x12)
 (r217:(0<=-22+(-1)*x12+(-1)*x17+x23+(-1)*x37\/0<=21+x12+x17+(-1)*x23+x37))
 (r218:(0<=-1+x2+2*x11+(-1)*x12+(-1)*x20+x26+(-1)*x33+x35+2*x37\/0<=(-1)*x2+(-2)*x11+x12+x20+(-1)*x26+x33+(-1)*x35+(-2)*x37))
 : False := by
 exact Gap74.uci (jYk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38)
  (b 109 (b 54 (b 27 (b 13 (b 6 (b 3 jV5B (b 4 (l (q (VYg~wf0))) (b 5 (l (o zsT (q (VXR~whp)))) zpo))) (b 9 (b 7 (l (q (a (jVa~whp~jVB) (v 8)))) (b 8 (l (o zNd (q (jVy~wf0~jVD~jVA)))) (l (q (qon~wlH))))) (b 11 (b 10 (l (o ziO (q xbF))) (l (o xra zpw))) (b 12 qUr qfG)))) (b 20 (b 16 (b 14 (l (q (jVU~whr~wgT))) (b 15 FI3 Vxf)) (b 18 (b 17 VMS (l jVpP)) (b 19 (l (q (xiv~wfR~zkq))) (l jVpQ)))) (b 23 (b 21 VO7 (b 22 VA4 (l jVpR))) (b 25 (b 24 (l jVpS) woe) (b 26 wvA (l (q (XcG~zuN~wgG)))))))) (b 40 (b 33 (b 30 (b 28 (l (q (wf0~jV5~wk7))) (b 29 (l (q (whp~jV3~wmX))) zoO)) (b 31 (l (q (jVz~zsr))) (b 32 (l jVpT) VQn))) (b 36 (b 34 FGl (b 35 qg9 (l (q jVop)))) (b 38 (b 37 (l jV3W) (l (q (qvP~woK)))) (b 39 xWk (l (o (q (wf0~jVz~jVD)) (q (wf0~jVz~jVA~jV8)))))))) (b 47 (b 43 (b 41 (l (q (a (a (a (a (jV5~jVR) (v 8)) (v 2)) jVW) (v 1)))) (b 42 wv8 (l (q (wgG~jV1))))) (b 45 (b 44 (l (q (whF~jVt))) zgQ) (b 46 Vl2 (l (o ziO zTF))))) (b 50 (b 48 jvu (b 49 jaK (l (q (wkI~jV5~wk7~jVX~wf8~wmr))))) (b 52 (b 51 (l (q (wkC~jV3~wmX~jVm~wgA~wtK))) (l (q (a (a (a (a (a (v 4) jV5) wk7) jVP) (v 8)) jV7)))) (b 53 (l (q (a (a (a (jVY~jV3~wmX) (v 3)) jVA) jV8))) (l (q (a (a (a (a (a (v 7) jV5) jVR) whr) (v 8)) (v 2)))))))))) (b 81 (b 67 (b 60 (b 57 (b 55 (l (q (jVF~jV3~jVU~wfR~jVA~jVH))) (b 56 zq7 zxJ)) (b 58 zlT (b 59 xBN jae))) (b 63 (b 61 (l (q (wgG~jVj))) (b 62 (l (q (a whF (v 0)))) (l (q (jVm~znR~jV5))))) (b 65 (b 64 (l (o zuZ (q (jVX~zrU~jV3)))) (l (q (wfR~wip)))) (b 66 (l (q (whr~wgH))) (l (q (jVR~wfR~wgF))))))) (b 74 (b 70 (b 68 VGX (b 69 XbA VPM)) (b 72 (b 71 (l jVpU) (l (q (zid~wgN)))) (b 73 (l jVpV) (l jVpW)))) (b 77 (b 75 (l (q (a (a (xth~jVm~jBn~jVA~jV6~qfk) (m 6 wfR)) VDy))) (b 76 (l (q (a (a (a (a (a (a (a (a (a (m 9 jVV) (m (-6) jVX)) zrU) (m 5 (v 8))) (m 25 (v 9))) (m (-14) jV3)) zsX) (m 27 wfR)) VDy) zKW))) (l (q (a (a (a (a jV5C (m (-51) jV3)) jC2) (m 161 wfR)) (m 10 wgN)))))) (b 79 (b 78 (l (q (VIB~wgb~jV3~wf1~zQu~whJ~jVb))) zh9) (b 80 jVhY qHc))))) (b 95 (b 88 (b 84 (b 82 qCf (b 83 qzX zh3)) (b 86 (b 85 zre zKs) (b 87 zC6 (l (o (q FoE) (q XaX)))))) (b 91 (b 89 (l XnA) (b 90 qBM (l jViK))) (b 93 (b 92 (l jV5D) qza) (b 94 (l jV5A) (l jV5E))))) (b 102 (b 98 (b 96 jVpX (b 97 (l (o (q (wtS~jVi)) (q (a (k 5) jVh)))) (l (o (q (jV8~jVE~jVA~wiR~jVh)) (q (a (a (a (a xIa (v 5)) (v 8)) wjk) jVi)))))) (b 100 (b 99 (l jV5F) xMs) (b 101 (l jV5G) (l VMw)))) (b 105 (b 103 jVpY (b 104 qSO xOP)) (b 107 (b 106 qMF xll) (b 108 (l (o (q (qnb~wfR~zkq)) (q (xMk~whr~zid)))) jVpZ))))))) (b 164 (b 136 (b 122 (b 115 (b 112 (b 110 jVlG (b 111 (l (o (q (a (k 6) jVi)) (q (zeH~jVh)))) (l (o (q (a (k 13) jVD)) (q (zY3~jVB)))))) (b 113 (l (o (q (wtS~jVq~wkZ)) (q (a (a (k 5) jVK) wjS)))) (b 114 (l (o (q xcx) (q jV3))) zzr))) (b 118 (b 116 qRh (b 117 zHD jVht)) (b 120 (b 119 (l jVr5) (l jVr8)) (b 121 xsr (l (o (q (a (k 4) whJ)) (q (wpB~wgN)))))))) (b 129 (b 125 (b 123 (l (o (q (zfw~jVH)) (q (a (k 8) (v 2))))) (b 124 (l jVkN) (l jVkQ))) (b 127 (b 126 (l (o (q (a (k 7) jVr)) (q (wrF~jVc)))) (l (o (q (a (k 43) jVz)) (q (jcB~jVu))))) (b 128 (l jV5H) (l VKG)))) (b 132 (b 130 (l (o (q (a (k (-48)) jVP)) (q (a (k 47) (v 3))))) (b 131 (l (o (q (zF8~whp)) (q (qej~wf0)))) jVpN)) (b 134 (b 133 jVhN (l jZ4)) (b 135 (l (o (q (qOq~wfR~zkq)) (q (qXI~whr~zid)))) (l (o (q (a (k 28) jVk)) (q (xEm~jVL))))))))) (b 150 (b 143 (b 139 (b 137 (l (o (q (a (k 86) jVm)) (q (a (k (-87)) jVX)))) (b 138 (l (o (q (a (k 58) jVE)) (q (a (k (-59)) (v 5))))) (l (o (q (zpe~jVR)) (q (zBg~jVU)))))) (b 141 (b 140 (l jV5I) (l (o (q (wpB~jVN~jVg~jVU)) (q (a (a (a (k 4) jVI) jVT) jVR))))) (b 142 (l (o (q (a (k 8) jVl)) (q (zfw~jVS)))) (l (o (q (a (k 38) jVk)) (q (a (k (-39)) jVL))))))) (b 146 (b 144 (l (o (q (a (k 116) jVw)) (q (a (k (-117)) jVd)))) (b 145 (l (o (q (a (k 19) jVp)) (q (xlx~jVf)))) (l (o (q (zS0~jVg~jVU)) (q (zzw~jVT~jVR)))))) (b 148 (b 147 (l (o (q (a (k 84) jVs)) (q (a (k (-85)) jVV)))) (l (o (q (a (k 63) jV4)) (q (jqB~jV0))))) (b 149 (l (o (q (a (k 42) jVk)) (q (jjH~jVL)))) (l (o (q (a (k 43) jVD)) (q (jcB~jVB)))))))) (b 157 (b 153 (b 151 jVhQ (b 152 (l (o jVpa jVpb)) (l VMo))) (b 155 (b 154 jmU (l (o (q (zeH~jVN~jVg~jVU~whr)) (q (a (a (a (a (k 6) jVI) jVT) jVR) wfR))))) (b 156 (l (o jVpc jVpd)) (l VZD)))) (b 160 (b 158 (l (o (q (wrF~jVN~jVg~jVU~whr)) (q (a (a (a (a (k 7) jVI) jVT) jVR) wfR)))) (b 159 (l (o (q (zpe~jVl)) (q (zBg~jVS)))) (l (o (q (a (a (a (a (a (a (a (k 2) wjq) jVn) jVS) jVU) jVz) jV0) whr)) (q (wh7~wkN~jVZ~jVl~jVR~jVu~jV4~wfR)))))) (b 162 (b 161 (l (o (q (qpU~wkN)) (q (xvZ~wjq)))) (l XdM)) (b 163 (l (o (q (a (k 64) jVk)) (q (a (k (-65)) jVL)))) (l (o (q (a (k 64) jVe)) (q (a (k (-65)) (v 1))))))))))) (b 191 (b 177 (b 170 (b 167 (b 165 (l (o (q (a (k 30) whJ)) (q (qXY~wgN)))) (b 166 (l (o (q (zF8~jVr)) (q (qej~jVc)))) (l (o (q (a (k (-135)) jVP)) (q (a (k 134) (v 3))))))) (b 168 (l (o (q (qU4~jVH)) (q (a (k 34) (v 2))))) (b 169 (l (o (q (a (k 16) jVl)) (q (zZs~jVS)))) (l (o (q (a (k 8) jVg)) (q (zfw~jVT))))))) (b 173 (b 171 (l (o (q (a (k 38) jVi)) (q (a (k (-39)) jVh)))) (b 172 (l (o (q (a (k 77) jVF)) (q (a (k (-78)) (v 7))))) jVhp)) (b 175 (b 174 (l (o (q (zAX~jVN~jVg~jVU~whr)) (q (zCe~jVI~jVT~jVR~wfR)))) (l (o (q (a (k 20) jVl)) (q (qo5~jVS))))) (b 176 (l VWn) (l (o (q (zHA~jVN~jVg~jVU~whr)) (q (zFN~jVI~jVT~jVR~wfR)))))))) (b 184 (b 180 (b 178 (l (o (q (zG4~jVl)) (q (zVA~jVS)))) (b 179 (l (o (q (a (k 94) jVk)) (q (a (k (-95)) jVL)))) (l (o (q (a (k 95) whp)) (q (a (k (-96)) wf0)))))) (b 182 (b 181 (l (o (q (a (k 143) jV4)) (q (a (k (-144)) jV0)))) (l jVql)) (b 183 (l (o (q (qk9~jVl~jVO)) (q (a (a (k 23) jVS) jVb)))) (l (o (q (zF8~jVN)) (q (qej~jVI))))))) (b 187 (b 185 (l jV5J) (b 186 (l (o (q (a (k 25) jVN)) (q (qyU~jVI)))) (l (o (q (zY3~jVN~jVg~jVU~whr)) (q (a (a (a (a (k 13) jVI) jVT) jVR) wfR)))))) (b 189 (b 188 (l (o (q (a (k 108) jVk)) (q (a (k (-109)) jVL)))) (l (o (q (a (k 326) jVm)) (q (a (k (-327)) jVX))))) (b 190 (l (o (q (a (k 218) jVE)) (q (a (k (-219)) (v 5))))) (l (o (q (a (k 54) jVp)) (q (a (k (-55)) jVf))))))))) (b 205 (b 198 (b 194 (b 192 (l (o (q (xQT~jVN~jVU)) (q (a (a (k 27) jVI) jVR)))) (b 193 (l (o (q (zBg~jVN~jVg~jVU)) (q (zpe~jVI~jVT~jVR)))) (l jV5K))) (b 196 (b 195 (l (o (q (a (k 29) jVN)) (q (qKc~jVI)))) (l (o (q (zS0~jVN~jVg~jVU~whr)) (q (zzw~jVI~jVT~jVR~wfR))))) (b 197 (l jV5L) (l (o (q (a (k 31) jVN)) (q (xzS~jVI))))))) (b 201 (b 199 (l (o (q (zzw~jVg)) (q (zS0~jVT)))) (b 200 (l (o (q (a (k 132) jVk)) (q (a (k (-133)) jVL)))) (l (o (q (a (k 398) jVw)) (q (a (k (-399)) jVd)))))) (b 203 (b 202 (l (o (q (a (k 66) jVR)) (q (a (k (-67)) jVU)))) (l (o (q (jAR~jVN~jVU)) (q (a (a (k 33) jVI) jVR))))) (b 204 (l (o (q (qez~jVN~jVg~jVU)) (q (a (a (a (k 17) jVI) jVT) jVR)))) (l (o (q (a (k 34) jVl)) (q (qU4~jVS)))))))) (b 212 (b 208 (b 206 (l (o (q (a (k 35) jVN)) (q (xrK~jVI)))) (b 207 (l (o (q (zQa~jVN~jVg~jVU~whr)) (q (zC5~jVI~jVT~jVR~wfR)))) (l (o (q (a (k 36) jVl)) (q (a (k (-37)) jVS)))))) (b 210 (b 209 (l (o (q (a (k 37) jVN)) (q (xFX~jVI)))) (l (o (q (xlx~jVN~jVg~jVU~whr)) (q (a (a (a (a (k 19) jVI) jVT) jVR) wfR))))) (b 211 (l (o (q (a (k 38) jVl)) (q (a (k (-39)) jVS)))) (l (o (q (a (k 39) jVN)) (q (a (k (-40)) jVI))))))) (b 215 (b 213 (l (o (q (qo5~jVN~jVg~jVU~whr)) (q (a (a (a (a (k 20) jVI) jVT) jVR) wfR)))) (b 214 (l (o (q (a (k 164) jVk)) (q (a (k (-165)) jVL)))) (l (o (q (a (k 165) jVD)) (q (a (k (-166)) jVB)))))) (b 217 (b 216 (l (o (q (a (k 82) jVo)) (q (a (k (-83)) jVM)))) (l (o (q (a (k 41) jVN)) (q (qVw~jVI))))) (b 218 (l (o (q (qUc~jVN~jVg~jVU~whr)) (q (a (a (a (a (k 21) jVI) jVT) jVR) wfR)))) (l (o (q (qwU~wgh~jVN~jVl~jVV~jV4~wgN~zhT)) (q (jVH~wf1~jVI~jVS~jVs~jV0~whJ~zQu))))))))))))
  (d 73 (d 10 (bKB 0x122e270e072f807000211617001a6401074c40622c423153494004864804857001a47c020c0fc374f2914c444850272502915e1480652056797be0cb93221bac9717c78100214e1b44b3c310bc2b3d54800e06a665202e2676ceb24c0b12a2fdc5a6582cd9cd4e13386c139f94ca038eafb5f15e0295ea1e7047b5cac9fe354a87d9fa704906ca051b43d59578833083121711c1f52110a253ca01aa24ef93be93b89de0595b29de758793b933a134532fda08a69d14467689d4fc349df75a27767410fb30b4129715c1f5229a2bbf79d0394980c0b1519bf4fe11f09812e04401ec4815dccd731ccb466b816c29028504707c4850316a6c6940402e63940201e4320180e29) (bKB 0x244320180ea6501c13c083974fcf3284c83373d22ea38ce8f21326bd769b99eff8f2f20c7b8f5f58706bc13110328a18a118128505a3218404048591129a20120504860678e9f079a42d398fa148d2311c8014784c7751e04c639c948645f4ea26a705a2e545e45d8e51a6d3b0cbd05dfeac292fd020e2419523184c0a92271a21128a1a404e44252dce58bce20c08e39ee242682aa5200905204904484f20e8caa224e3e03eb9f0e941f06fe96a0714f293a854433e3c09293a1c4fc21115e6e7a5a457148745020f6d01112c571f04fc10411a140a41f521c87936d1fae905095a20d8f074cf94983d5343e318b4f496d25340501f0f68a34914df40420048644e07c5b29d3714212584a2381aa39d8f388a6939a9ba9371727618ea267dc43929d50819f9109a0493eaa39303dbe8b489730cc1c8b79449618a9a229f9e4b4ae8e885a4bac27ce1f89e7523e4c8f61e5e525401ad128ce9929d395e2b49984272ac3823d7c5ed3a34d3525483e1488f1c2fca9e00002a4ba4995c2d0fce4bdde974c57941764792ed75491704caf3a2144409ae578e9c7421a10eac5720211e250fa5e34210a10a44120d1a96c4d090449405485a3fac165c4e34f89af09c1103cbc54b05611138c29a71782d644bc56180eeb4199c69f135e1382207978a960ac222718534e2f04f225e2b0c06f5b180c2e19844061b0986514118d84351034648892814070646d06433ae1743879cf73c27b26a06126409ec970a1c84918e8c8a792be24a662892ae1c8bebc3c1d27b7e13d93919340f59242480cb4248c746453c95f1170913230249570f4575f15602f0bc5f9ebf174c0bb2e8bb83ca997494813353aa04144814fa84eb86e2795be17ae7db911e040baa0d6917a5c52454389f9520c2204cb9ec47a3c10e4475f17b528557a5c59f0a4478e17e54f00002505dfe570519a150c81f1785c2fa911a34295302ca9d1a0958718e34f60d6a3f570b83f123b)) (d 79 (d 83 JL (d 56 (bKB 0x3929184141fb3674f49488aa6b93623495da93f27a4fe9e938f60dbda4d4150a98a65eb98d838d4111cef55170437ba6146a286aa3d8f1a393a45272c8a82bd751d34b55693e41c828503a07cc7280403e39785fc47232985c62c2069c4d1d21428ed11b4422b3698c55c3309c6ff750c8dd3c844a7823230c0b8f8610a8690ac87780a8cb9066cd8364f787877a6eec4637c5f2768cd9389756155a5449d589ba9244908117b1686442e39d64ac2a07c867eb3f2ea81c0092a121503ab028de38f1baf8110ce4d3fc3e0243332668f8dd71ba36972eb0210ccd40bf0e6121618c1f99efe81977ad0227876e3e149b6e51998738a52660c29c1581077d199198d00a67fb3f118df3a11) (d 57 (d 89 JQ (d 4 (jU 5345936 0x5ebd7985d5d3d5153fa4422e00108e95913) (d 85 (jU 12882458 0xbff9ebff57e5d7fe014f442ffd2692ffb65754c7f17fcbfa2ffcbf6e63f914a130a64b98cc84c84c0b93517feb2613) (d 86 (uCP 0x179f8cb905d9f4e8d094f0174feb014cce5613) (d 46 (uDe 0x14891182469448a45844011240a2137cb0520c010904c640929453424) (d 82 (uAz 0x91910ac52) (d 9 (uRW 0x4be9f826f8a7c051820a7ccd129fb125b05a453c4b12c704f7ad1b6244e29fb2c4a7a7e498e2d4) (d 95 (uPK 0x23bef37f5e3bc0d2446477b6a51ddb3357bd23b847723bd1c3e61e7ef46fe2699b3d273c679bb548ef5a693) (d 92 (bKB 0x3118c9c3f321943cb9b9facd97a6a3d4a8275ed0a3f0b4c264e22ff422c0800a3c01834e494f82122126e6f44bf96d96fcce3c9f2d008ab43322f2e08e2c37e38c2e25782d9de0b0e08fcd66334cb0693f614714342a83f86cfad8f89a286ba9e090260a7e39e08a8829e12ce1525f93f5c1f13456c30452004fa3842a0000470fe12a4e25f4fc137b98e14f80a30414f99a253d2637892d82d229e258963cefbd68db122714fd96253d3f3f5a829a3e33f399e0cf3f819f33004410cc59470827464591648c27fdced39328c9e6ac8320cace8c96622622e884be7e8ef84dc9c420230cc422619c7f298ab3866279c190fac53c557c192cccd2641953322612725322a03e0d) (d 102 (d 103 (uX8 0x71beb373e325fc3dbd3547c094cc2151f5ed28d5b7c915fd71a3d1ab1b92e30f41de75fd12fe09a49b2749cfc67e63575db92547d62693) (d 104 (d 105 (uFE 0x638f80bf4e67c1fc044a03f9c8cc863680f9fc2a53221c0efedf248cc7a8279ffd7e894) (d 106 (uAR 0x801562108d) (d 63 (jU 8555035 0x31e337a2e7a67fea2c11516331bcded931f46873976b1d398a71e39c9930ded78645a9c9) (d 107 (uIS 0x24cac44458fee0125ee3262f63fc937b03d27b21e38e3762d9245c0220962d022e02e3ee3f7b5b142e4) (d 108 (uEe 0x5b89c2df3c29cd52dc0645b9cc4b73f2bdda65ba58e8f75315e80104421b02c12dcfed5a9004) (d 109 (jU 3183370 0x7201e3c3301222c43) (d 110 (uBR 0xbe3e173cb1ee24f012279989c56a636b3381c4a450fdb2ee31a3880400027c981c66a5d4f) (d 111 (uVv 0xa63f9e8fd72538dc3dcb9313271ee1fe8c1a70e5ee49c81e68a9000203a3f8c98f27f13) (d 112 (d 113 (uAO 0x14f432010098) (d 114 (uE 0x8074574261) (d 7 (d 115 (d 116 (uBB 0x4f1904da799f5cce02210339c8e5840b7467193c930f96d6e723925baf99e64b2ab74f) (d 117 (jU 8590103 0x198e4c0d67c5e7c00a0c678cfb32c84d8abeb307e6994605893be9f13b3c7f307b22f) (d 118 (d 119 (d 120 (jU 6427293 0x2c41728caa7dcbb5a7942744c89e981691921f29088bd946c2b1a569cfc8313b27) (jU 5348122 0x1b0cf9745ef5c1f1cba715cb67873e4c4fe2c5b3c29d830be3fe785f)) (d 121 (jU 5315348 0x6c9ac4bcb48165b3346f8802883568279dcb8da87f) (bKB 0x7a08804ce1717c9f32284cd28d14094926922086ca2d02ccdd20324d828118b87a0fbc1b072fba38bb5c59596938581a5a193c6465a56298c0c6e3f5b317c1406c603d07decf87d3f09cfe8040b0f9fc4cd194fb5a1e9482723e6c241070945cf4d4d8f22b51ea81899e9c3b85e09068442a191820a80a2476288d0399fa03d46586c201e0f8744225148b0803253a9446818bbc61cc6a391e90489ac924d28954b25c803f92e03c1f30994d18cda713a5b3e11e945e39627f174c698f4e8d12f9182681aa2ecb93ddb2749d924bc7e87f0f60752948f11f06972fc7b88fd3dc6d8f6763622f48f28f466a62f4457533047980b320322f9fa95e104b7fe68c66d389d2d9e4faf47bb7e3a8cc79c627cb130451d9f4a6e729c78fcb13c1026c603407d4af17edcfcf9f4fc763e78e23d2f2bd6698f40ff24f05e60cc33e7eae92074fba55e2fcf9f9f3e9f8ec7cf1c47a5e57acd31e81fe49e0bcc19867cfd5d240e9f742e139f2d245f2443d410604a25e4000ebde787b7cde78d194f393e3ce312153d6c0044abcb4b53c14d271f80f1f28081353e2083e3b3e13bf676b4dedf9ff2f1a8d8ec5780d46d9062bcb5a262b93b3d950a62bb315d62a5d98578f88a3dbd054646b2315e7e62babef481aa35343983f18b9cadb8eb94769eb5ae3d757689bea254b943ea43f4d3550fab5cfd17a4e0a325362283e283f573f1e5ca74f226f1f9f1e2d19136049901f9620c701b78f8fda94c81e3cf802b4120089553091ec18020204c62931088123bee0bdeb59190b67b5f47434288892e5982061219052ae2c8b24b8223d14e80ba2f20a3453a2483e8be22ffbb51e45f05e67c36147c798bc068c4818bcf6988be671af80c5c568d19b714583b5e97897ab08619b095e8c062eaec2833baebc5fa7e7cfa7e3b1f3c711e97ccd31e835ef24f28330cf9faba481ab9efc0f59bd7c7619a79fd7cf1c541697aee13481d57976058769781663931faabe480c2353c2483e41c2bc90e3ee5fc0ab71cae00457243351f80ea7525120c2a5809e2c04cf0ad5042b9fd5408cf82738fc2f14ded1916a7f6bd3a345222975984189190aab964b29708abd1fa05e2e9e1fb6fc31e1fc3934c968f6d494a2437c7f78008bde3d117b8b8492ab9ee6f723d91c07e6544aa9a0010ddb68fde3f7b95e80818935343383e5e05a1f8349e592b867d96b810650624bd080a246201583fe0eaeb86144f3eb85c484a2292d342011210486ac98992c295e3029007169e0a035382283e71cdc5d775e58e3e2f23c7a3ad23a8e91c8e0dc8f0ac4ac8d4708c00ac271e7d1c7d1b02624b7e28223d4c12a7a6bd2214d221408a6e2044f44e021891084243a3f4a8c081db6f7c2f578e4cbf2b75e67ab09e4c539b44659a4e244cd094aecd3308126873e19277ac882335f008b0b12cf048f148486810aa4920e34e2161ec04fa010c0733f60fe8e5e4bd7c58e7ea40fc88fa119e196f0f3fc8918906013633f821e3e72cc820b2f711a79e9f1b1e7180a08ba98e2411407f682e4131d24145d080a1353a1c83fb8dcffa7fa3e910acdb46f840059838ef1eaf608fe1531ee10ba00b345e2051485420850156d206146241283e5f))) (d 160 (d 124 (jU 4266769 0x2f6eb0d275a45756e3788050d771cb787f) (d 125 (jU 5282587 0x3c5df13d1d9e4f8cc7a4203d5d4c902c1c03fb41720985f09ee84) (d 127 (jU 4201237 0x45c9e03a4f68c5b590558837004893c08382bdd12a7f) (d 133 (uSp 0x376befb85fe97d2214d11b68cf840059834778f1de87e87f) (d 135 (uL0 0x13b19dfc3e744c57a9e4611a7b1c9de00426502779938cec53a466929849d9cec93a44e3399a4a9c29e6a732779fcecaea74) (d 136 (jU 4264603 0x20f5f1e0d4eb5a1e948269a4b01203c08bc6328255a3e0c4e27) (d 120 (d 138 (uMP 0xa41fb13a1f4e5ad7985c7d13a68497287d487d1a6a4295ae7e8ba27) (d 139 (d 140 (d 141 (jU 6331035 0x13cb9f0ff3cfa7c6c71ea03cc47a66c2898763d4cdbb481319f3f0f684) (d 142 (uRu 0x76f1e45f117fc722f82f33e1b0a3e3cc5e0346240c5e7b4c45e3b4f38d7c062e2b468cdb8a2c1daf4bc4bd58430cd84af46031757614) (d 143 (jU 5345950 0x5e1f17d7626c96a7ed743e9a52a5197b310c9079145d759599711791d1f41726ba7) (d 144 (jU 6427294 0x67fe5d5ec4d190d3bb5a7942744ca136605a4e487ca4222f651a8eb16569cfc8313b27) (d 145 (d 146 (uCE 0x3f6fa0ff9cb94e9e44de3f3e3c591f2c89b024c80fcb106380dbc7c7ed4a64) (d 147 (jU 5247644 0x6d9c4587e6b0a753975ac7ad5a59abd405961479611f2a54b147ab59f2972a7) (d 148 (jU 11672216 0x677089fae2675ded3c3ccdb1f3bc709f58cef6cee4cee1dcc6776cee8ced0ce8a0d6f70b036cef3f6775774) (d 149 (jU 4233888 0x1d5de1fbe78d194f393e3ce31144a9eb6002255e5a5a9e0a6938fc078f94) (d 150 (jU 9441945 0xb69ec62c79954be95396f5d8c002632c68b5b1c2d608a549ac47d8e2c3f8242006e9bc9d8cfac5d8dc) (d 151 (d 152 JR (d 154 (d 155 (uVN 0x9e1f0fe7e7c9f198e3d407988f4cca32144c3b1ea1fda08c82633e3f0f684) (d 156 (uSf 0x1b8de7fc9fe47d22159b68df0800b3071de3caf6087f) (d 157 (d 158 (uVN 0x9c9f0feae7c9f198e3d407988f4cca32144c3b1ea1fda08c82633e3f0f684) (d 161 (jU 5282588 0x7c0e5fab9e0f27c6639ea079a26c5127c0fa65b89e4f5204c2f8f684) (d 162 (jU 11836188 0x9d84ef849fafe7458ac9e611a798e9de00426504ef32719d8a7499a4a6127673b24e9138676692a70a79a9cd3bc7f3b1a788ea74) (d 163 (jU 6427422 0x20383069fb09a32a93b9ad3ca13a26427a605a46483e52110bd946c2b1a2b4e3f20c27627) (d 164 (jU 6363934 0x5e0bacf67c574531c7a4079667266e049f8cf24d1b4713e920130c78ff5504) (d 165 (jU 12917535 0x133e39b57d674f942ec64f4859ac4c7563804445b0563a4cc2b1622417b69f2e3e53ac453307c83f5ed9f947e525eda5602b13560d58e3fac557b71584) (d 166 (d 167 (d 168 (jU 3187474 0x1c2bbdd0059a2f1028a42a104280ab69) (d 169 (jU 5315346 0x2f0b8fd7b3e1a4e5a40bc5b8cf100a19771cb787f) (d 170 (jU 12884764 0x9de277fa7ce898af53c8c234f2de7624ef002132813bcc9c67629d233494c24ece7649d2270ce6692a70a79a9cc9de3f9d8aea74) (d 171 (jU 6427423 0x38f139a7ec2722993b9ad3ca13a265094ec0b49c907a390885ecc99561395a79c2720c27627) (d 172 (uSf 0x6e337fd2fa4429a26da37c2002cc1c778f1de87e87f) (bKB 0x2655a801403758d0294f835a801403758d0294fae57ac1002866eb1a0529f62b259ad16ab6400b5a1e401504781f37dbae172ba400a69bac6814a7ddaf17abe5f8803f50a974a2340e67f01002a65523a8a11a07cdf82c261a00558dd6340a53f118ac663b2192ca1003108ea288681b3be5a00578aa475142340f9bf319ace400b09bac6814a7e7b41a2801643758d0294fd269b51002ce6eb1a0529faad66bb61b28016c3758d0294f82dc378ff25f488566da37c2002cc1c778f0ef59820fe15cae2c62c75cb73e5517d29396daec60013196345ad8e16b0452a26b10fb1c583f8242006e9bc4ec63eb13b1b812026322e83ef0fd39e7e78d19279c9d8f38c4512a7ad80089579696a7829a4e1f80f1f2808136402203e27613bfcfb9febf9d131593cc234f31c9de00426502779938cec53a111f266929849d9cec93a44e19ccd254e14f353993bc7f3b15d4e818936383a03e6e37bdf89fe23e910acdb46f840059838ef1e2bd820fe16cae3e1fe1d3dbcf93e331c7a80f311e9994642898763d43fb411904c67c7e1ed081fc8e6e37b7f89fe23e910acdb46f840059838ef1e2bd820fe16cae3e1fdbd3dbcf93e331c7a80f311e9994642898763d43fb411904c67c7e1ed081fc8e6e37b1f89fe23e910acdb46f840059838ef1e2bd820fe16cae3e1fd5d3dbcf93e331c7a80f311e99b0a261d8f5336ed204c67c7e1ed080c136362103e8cb83a6fb4462189ee35d3a504e446534602ca3893924115b14651ab0d0ae9c3f9034b09e0c4373a2803fc5f36bcfb09b25a4fcd741f4d29528cbd9886481e450baeb2b32e22f11d0fa0b89ae4e0a3263c2683e9d84efe8fce898af53c8c234f18e4ef002132813bcc9c67629d233494c24ece7649d227067334953853cd4e64ef0fe7615d4e818937363683e40092340044ce3e1f8f8f673c1e4f8cc73d40f344d8a24f81f4cb713c9ea40985f1ed080a136382083e3e1fc5d3dbcf93e331c7a80f311e9994642898763d43fb411904c67c7e1ed081fc8e6e379bf89fe23e910acdb46f840059838ef1e2bd820fe16cae3e1fbfd3dbcf93e331c7a80f311e99b0a261d8f5336ed204c67c7e1ed080c136362103efc739fa7e5e23044f26d766c5892634a93026480b5a28ca35428a1a24630fcad44821cbe26c3343f84b1dcb235f3780412ec26f34dd9190ec69b9a6e44d94c0854fb376b9bdd375ed2126472c2883e385ed75e7ed191693f9af4e8d1454514bacc20c48c8555cb2594b844af43f40bc5c9e0a3363a2603e27613bf67b9febf9d131593cc234f31c9de00426502779938cec53a111f266929849d9cec93a44e19ccd254e14f353993bc7f3b15d4e818936383a03e6e3789f89fe23e910acdb46f840059838ef1e2bd820fe16caef87d6e3dbdf27c6639ea07989f2322898ecf50fed08c82637c7e392dd080a136382103e30685f03293ee581e692430566b0c69253061ca9be1fe08247281a03ef0403afcaa53def3c980083c08b1070c032847be512082462c1903f72c11634bd4ff5f49fc38504c2c9f964523363af2e00e92f2e553f3794953f6b94f8585e5025e579492d09ee145c2ac8c048cd42445e5c7f7945791881ab36384003ee0e479a7f688c6327b9ae9d2827223242363009d4712724822a9ca328d2716ce69c7f20689c9e0c4363e2a03e4ec277d0e93f5fce84ec3b22798469e63a77801099413bcc9cd3a12734c1a7789db27489c07e59d8ced54e14f3538bf3b15d4e816936383703e3e1f9fd3dbcf93e331c7a80f311e9994642898763d43fb411904c67c7e1ed081fc8e371bf5f93fc8fa442b36d1be1001660e3bc795ec10fe1649e3e1f99d3dbcf93e331c7a80f311e9994642898763d43fb411904c67c7e1ed081fc8e5f)))))) (jU 11672346 0x13bc09dd23fafaeb97672fe98f3be244a9c4ef911f29de847d9fdc3b369de04ec8ecb4f337b069b1cef8fd3bd8c7e64)) (jU 12720923 0x1d989dfc11fd7cbae4ece5fd31d3be24454e13be423e49de823ec7f70766c9de027643b2c9e66f60d3634efd2779277b0c7e64)))))))) JU))) JV)) (uB 0x401fc97))))))) JW))))) JX) (uAO 0x10064a75288d))) (jU 5346078 0x1f9f4c4d8ad1e63e0fe796b95c3e9e183da227659a5730a38649001e1f62ba13)))))))) JY)))) Jb) (d 115 (uA1 0x88084a7df126c7226029113334620fcd7a8a1100814423275d59af2885111af424cea113934a229af29c538094) (uFO 0x18f14c9ffc58b1cb780e45bce71b63f366ed82d2b6458fa3b3678d9a30728e2816f99cada9b318c319184))))) (bKB 0x1407ae4074df6f21327df89398e44e02c889ccd8c494da1afa8b0890212892333aeb66be5145148d7d0999da1138fe254d7c11027896009a0cf47b9a2c19209)))))))))) (bKB 0xda4d69390dcfe7f9e48a7b2be6f9ae5c2c3c345c342b966d0b0500090a25efd4080a347301f03e8567e89c47991a519ff600a5f62722eac841366fa24e2ea4a4426149dcdb4d85feb43927d10904b29b09e14837322e03f1268acae84cc40720852e6f0fd051d27d7668226caaad26292ca88de27c5440894a22c3f48ae280a037302003e09))) (bKB 0x280f5c9b49a4e9dfcf675bd9fdeefeab4e00c969c998a07a2df64ee5fc8b4da07ab43267daa4fe4fe13c2ce241b207c7e5a6579e40b41b1918c1f229c3f24ea1ea99e2469c100497046ba29c28a0474b9a7009024b367b0db587b32cc869395920b8088e0fd9648710b49b9a18c1f9209))))))))))) (bKB 0x501eac9481432f0bf88e46530ba3881a68e2248e90a147688da21159b4c62ae0e534281c83ede6fcf3207010dd88b8168ba9624f221a410b0d7602b820c2372e1a83f7afd2234aa2e40b2a6ba4acaa315c7660c57753e1453e09)))) (bKB 0x1407aa4512c9cc0e531c8e0adfe831e78b5249641e11c8084d5e2b257a554123c2600960a8c210ae4d29aa0aa96222d8e12500d6435e5de9364e45b06b7d5a99dd9dd749c4f10354e8342a050cee4b78c280f41082819911c1f5dffb3660e4d81468225113011a813c618ac698a307e94d41748d11361d2ee5d1745ea109392971381f041c1c8cada4d17ff9e9b59cd9e1d2ef75fabbfc0146a20eff24d147fae699bd4de48efed1febbe37de4af206c3a31fc423fe3f3bfed986cc8d84d910c49b1c1c81f9e71578ce42b1f0d2398e7a9800201240d2c68393982d079611215968306829a0d0d03390ac13c676cc7d06839fb41e4f309e684f113c90c01a9c1d41f92677f73f3efc89f1eb9eaf07ca2787de8ef9de93ac2272658613ac226961a3de859c181e98c310c9c89eae1ecc33431192167253a3403e237fa7e29f86b91c897053a38e23946b18229191c7244212201112409525f1668822509102252be2629c14c08721c82865ff7617ca942b5e89ae292e91dc85e50534040ad662bd454430afe0c9500e5bfcbb61a6e6b1e158e7c40053f106989e1023979e5b3942b03fe58f2c8202e60262d7b83dd7c485632411f93160624d4c8c80f9c8bc34f2f7a4fc9e00897e0d37ead267bb3dd7a4f14a8f49d0341521499ee4bfc61d7a0424c68604d07dafd80c7de75f5079160841af3f4f5a3119e4d7dd61ac9a8eb0327f3cb03100206d7dd64219c24e68645207c49c9403547b57ccfa7864a3e1467956ba23d573d578abaa46dc6895cb85c548a47aaea3ed9875b8448adfef35f3e0f458425af3ea36267a6bcd64f58d69a9d60c9f9eb01b200804063d6913cc443bce522ff491f9bbe001602d6505e1246322e7ec02722e6917d245a96b90cdab00881290ef00ef01de8b1383138a45f705ed566ce1cc34303583e55ffb695be2aff9e6c3e0098163087e4abfc95b255fedbe191e9557e3cabfe55f6e3d2a94915782af0abe61a043404d80abfefd5faafb661ec24343b03ee2721ca6ff9787f68e40200fca8fa169c043f33f4ea45ea805a7e80827ecff319c3babc102783deef5c2f6bc5cae69535d21be8ae2801228c85ed77457080a3362e1d03e207fff370767b7678028924c3b3c9344ecf20226dd9d933b3a7611fb2d0112d8fcf60ecf67677d922f8fcb682c54f00e8ae84c2052fe29e864020130062ee72385f37df9488d52ec0b22e29174959238cbb306b44f830cdc98600f8be6fbf2c8c6d6cc45cac14ac94889cad1ca4484884056c47908310dcb8740f9c010be6fbf17a705eecacec7cac14ac8837f923002804102202060bc3fb0ae080c437322183f7e6fbf8be9e0beee573b8fcae0b2b91437fc91c0450080888c060705f0fee15c280e537322483e2f9bdf09af9c2f07dab03e4fab0aad2a2460ffa429020a14800041787ec37220c427362303e47)))
  ⟨⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨⟨r16,r17⟩,⟨r18,r19⟩⟩⟩,⟨⟨r20,⟨r21,r22⟩⟩,⟨⟨r23,r24⟩,⟨r25,r26⟩⟩⟩⟩⟩,⟨⟨⟨⟨r27,⟨r28,r29⟩⟩,⟨r30,⟨r31,r32⟩⟩⟩,⟨⟨r33,⟨r34,r35⟩⟩,⟨⟨r36,r37⟩,⟨r38,r39⟩⟩⟩⟩,⟨⟨⟨r40,⟨r41,r42⟩⟩,⟨⟨r43,r44⟩,⟨r45,r46⟩⟩⟩,⟨⟨r47,⟨r48,r49⟩⟩,⟨⟨r50,r51⟩,⟨r52,r53⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r54,⟨r55,r56⟩⟩,⟨r57,⟨r58,r59⟩⟩⟩,⟨⟨r60,⟨r61,r62⟩⟩,⟨⟨r63,r64⟩,⟨r65,r66⟩⟩⟩⟩,⟨⟨⟨r67,⟨r68,r69⟩⟩,⟨⟨r70,r71⟩,⟨r72,r73⟩⟩⟩,⟨⟨r74,⟨r75,r76⟩⟩,⟨⟨r77,r78⟩,⟨r79,r80⟩⟩⟩⟩⟩,⟨⟨⟨⟨r81,⟨r82,r83⟩⟩,⟨⟨r84,r85⟩,⟨r86,r87⟩⟩⟩,⟨⟨r88,⟨r89,r90⟩⟩,⟨⟨r91,r92⟩,⟨r93,r94⟩⟩⟩⟩,⟨⟨⟨r95,⟨r96,r97⟩⟩,⟨⟨r98,r99⟩,⟨r100,r101⟩⟩⟩,⟨⟨r102,⟨r103,r104⟩⟩,⟨⟨r105,r106⟩,⟨r107,r108⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r109,⟨r110,r111⟩⟩,⟨r112,⟨r113,r114⟩⟩⟩,⟨⟨r115,⟨r116,r117⟩⟩,⟨⟨r118,r119⟩,⟨r120,r121⟩⟩⟩⟩,⟨⟨⟨r122,⟨r123,r124⟩⟩,⟨⟨r125,r126⟩,⟨r127,r128⟩⟩⟩,⟨⟨r129,⟨r130,r131⟩⟩,⟨⟨r132,r133⟩,⟨r134,r135⟩⟩⟩⟩⟩,⟨⟨⟨⟨r136,⟨r137,r138⟩⟩,⟨⟨r139,r140⟩,⟨r141,r142⟩⟩⟩,⟨⟨r143,⟨r144,r145⟩⟩,⟨⟨r146,r147⟩,⟨r148,r149⟩⟩⟩⟩,⟨⟨⟨r150,⟨r151,r152⟩⟩,⟨⟨r153,r154⟩,⟨r155,r156⟩⟩⟩,⟨⟨r157,⟨r158,r159⟩⟩,⟨⟨r160,r161⟩,⟨r162,r163⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r164,⟨r165,r166⟩⟩,⟨r167,⟨r168,r169⟩⟩⟩,⟨⟨r170,⟨r171,r172⟩⟩,⟨⟨r173,r174⟩,⟨r175,r176⟩⟩⟩⟩,⟨⟨⟨r177,⟨r178,r179⟩⟩,⟨⟨r180,r181⟩,⟨r182,r183⟩⟩⟩,⟨⟨r184,⟨r185,r186⟩⟩,⟨⟨r187,r188⟩,⟨r189,r190⟩⟩⟩⟩⟩,⟨⟨⟨⟨r191,⟨r192,r193⟩⟩,⟨⟨r194,r195⟩,⟨r196,r197⟩⟩⟩,⟨⟨r198,⟨r199,r200⟩⟩,⟨⟨r201,r202⟩,⟨r203,r204⟩⟩⟩⟩,⟨⟨⟨r205,⟨r206,r207⟩⟩,⟨⟨r208,r209⟩,⟨r210,r211⟩⟩⟩,⟨⟨r212,⟨r213,r214⟩⟩,⟨⟨r215,r216⟩,⟨r217,r218⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def utA : RArray Formula := (b 138 (b 69 (b 34 (b 17 (efR jVpO FfR znY (l (q (VYg~wgN))) (l jV5M) VVa (l jV5N) (l (o (q FKj) jV5O)) zjZ (l (q jV5P)) (l (o zpw (q jV5Q))) (l (q (qu9~wlH))) (l (q (jV1~wrk))) (l (o ziO (q qUS))) (l (o xra zGM)) qfG (l jV5R)) (b 25 (b 21 (b 19 (b 18 FI3 Vxf) (b 20 VMS (l jVpP))) (b 23 (b 22 (l (q (jVU~wip~zid))) (l jV5S)) (b 24 (l jVpQ) VO7))) (b 29 (b 27 (b 26 VA4 (l jVpR)) (b 28 (l jVpS) woe)) (b 31 (b 30 wvA (l jV5T)) jV5U)))) (b 51 (b 42 (b 38 (b 36 (b 35 zoO (l (q (jVz~zxy)))) (b 37 (l jVpT) VQn)) (b 40 (b 39 FB3 qyN) (b 41 (l (q jVpe)) (l (q jVpf))))) (b 46 (b 44 (b 43 (l (q (qvP~woK))) xWk) (b 45 (l (o jViq (q (wgN~jVz~jVA~jV8)))) (l jV5V))) (b 48 (b 47 wv8 (l (q (wfR~jV5)))) (b 49 (l (q (whr~jV3))) (b 50 zMw Vl2))))) (b 60 (b 55 (b 53 (b 52 (l (o ziO xpK)) (l (q (xTj~jVs~wf8~wmr)))) (b 54 (l (q (FE6~jVV~wgA~wtK))) (l (q (jV5W~wmr))))) (b 57 jV5X jV5Y)) (b 64 (b 62 (b 61 zq7 zxJ) (b 63 zu9 zlT)) (b 66 (b 65 xBN jae) (b 67 (l (q (wfR~jVj))) (b 68 (l (q (a whr (v 0)))) (l jV5Z)))))))) (b 103 (b 86 (b 77 (b 73 (b 71 (b 70 (l (q (wgH~wjc))) (l (q (wip~wgW)))) (b 72 (l jV5a) VGX)) (b 75 (b 74 XbA VPM) (b 76 (l jVpU) (l (q (zid~wgG)))))) (b 81 (b 79 (b 78 (l jVpV) (l jVpW)) (b 80 (l (q (a (a (a (a (a (a (a (a (m 10 jVV) (m (-7) jVX)) whp) wf8) xTJ) VIY) zsX) (m 10 wgH)) (m 5 wgG)))) (l (q (a (a (xth~jVm~jt2~jVA~jV6~qfk) (m 6 wgH)) VwA))))) (b 83 (b 82 (l (q (a (a (a (a jV5C (m (-51) jV0)) jC2) (m 161 wgH)) (m 10 wgG)))) (l (o (q (qFf~wjc)) (q (zTK~jV4~jV6))))) (b 84 (l (q (VIB~wgb~jV0~wf1~qdR~whF~jVb))) (b 85 qBM jVpX))))) (b 94 (b 90 (b 88 (b 87 qzX (l jXp)) (b 89 zh3 jVpY)) (b 92 (b 91 (l (o (q (XnW~wkZ)) (q (xvR~wjS)))) (l Fx2)) (b 93 xOP qMF))) (b 98 (b 96 (b 95 zzr (l jVpL)) (b 97 xzV (l (o (q (a (k 25) jVm)) (q (qyU~jVX)))))) (b 100 (b 99 (l FqV) (l (o (q (a (k 19) jVE)) (q (a xlx (v 5)))))) (b 101 (l VKx) (b 102 qRh (l VNc))))))) (b 120 (b 111 (b 107 (b 105 (b 104 jVpZ (l (o (q (a (k 25) jVE)) (q (a qyU (v 5)))))) (b 106 qtX (l (o (q (a (k 25) jVs)) (q (qyU~jVV)))))) (b 109 (b 108 (l (o (q (zG9~jVD)) (q (zQP~jVB)))) (l (o (q (zj1~wgh)) (q (a (v 8) wf1))))) (b 110 (l (o (q (zHA~jVy)) (q (zFN~jVa)))) (l jVhl)))) (b 115 (b 113 (b 112 jVlG (l (o (q (a (k 39) jVw)) (q (a (k (-40)) jVd))))) (b 114 (l (o (q (a (k 13) jVF)) (q (a zY3 (v 7))))) zHD)) (b 117 (b 116 (l VRm) (l jVkN)) (b 118 xr7 (b 119 (l (o (q (a (k 21) jVk)) (q (qUc~jVL)))) (l (o (q (a (k 31) whp)) (q (xzS~wf0))))))))) (b 129 (b 124 (b 122 (b 121 jVhs (l jV5b)) (b 123 (l jVsB) (l (o jV5c jV5d)))) (b 126 (b 125 jVhY xsr) (b 127 (l (o (q (wtS~jVN~jVU)) (q (a (a (k 5) jVI) jVR)))) (b 128 (l jZ4) (l (o (q (a (k 29) jVk)) (q (qKc~jVL)))))))) (b 133 (b 131 (b 130 (l (o (q (a (k 28) jVe)) (q (a xEm (v 1))))) (l (o (q (zpe~jVp)) (q (zBg~jVf))))) (b 132 (l jV5I) (l jV5e))) (b 135 (b 134 (l jVwU) (l jVwV)) (b 136 (l jTq) (b 137 (l (o (q (a (k 37) jVk)) (q (xFX~jVL)))) (l (o (q (a (k 16) whF)) (q (zZs~wgG)))))))))))) (b 207 (b 172 (b 155 (b 146 (b 142 (b 140 (b 139 (l (o (q (zQP~jVg~wgG)) (q (zG9~jVT~whF)))) (l (o (q (a (k (-79)) jVP)) (q (a (k 78) (v 3)))))) (b 141 jVhP (l (o (q (zr0~jVS)) (q (a (k 9) jVl)))))) (b 144 (b 143 (l VNR) (l (o jVpb jVpa))) (b 145 (l (o (q (a (k 47) jVk)) (q (a (k (-48)) jVL)))) (l (o (q (a (k 46) jVF)) (q (a (k (-47)) (v 7)))))))) (b 150 (b 148 (b 147 jVhR (l (o (q (a (a (a zHA (v 6)) jVl) jVO)) (q (zFN~jVQ~jVS~jVb))))) (b 149 (l (o (q (a (k 51) jVk)) (q (a (k (-52)) jVL)))) (l (o (q (a (k 152) jVm)) (q (a (k (-153)) jVX)))))) (b 152 (b 151 (l (o (q (a (k 102) jVz)) (q (a (k (-103)) jVu)))) (l (o (q (qvQ~jVH)) (q (a (k 26) (v 2)))))) (b 153 (l (o jVpc jVpd)) (b 154 (l (o (q (a (k 55) jVk)) (q (a (k (-56)) jVL)))) (l (o (q (a (k 54) jVe)) (q (a (k (-55)) (v 1)))))))))) (b 163 (b 159 (b 157 (b 156 (l (o (q (a (k 27) jVR)) (q (xQT~jVU)))) (l Fe0)) (b 158 (l (o (q (zG4~jVr)) (q (zVA~jVc)))) (l (o (q (a (k (-62)) jVy)) (q (a (k 61) jVa)))))) (b 161 (b 160 (l (o (q (a (k 63) jVk)) (q (jqB~jVL)))) (l (o (q (a (k 188) jVw)) (q (a (k (-189)) jVd))))) (b 162 (l (o (q (a (k (-127)) jVP)) (q (a (k 126) (v 3))))) (l (o (q (a (k 31) jVp)) (q (xzS~jVf))))))) (b 167 (b 165 (b 164 (l (o (q (a (k 65) jVk)) (q (a (k (-66)) jVL)))) (l (o (q (a (k 65) whJ)) (q (a (k (-66)) wgN))))) (b 166 (l (o (q (a (k 98) whp)) (q (a (k (-99)) wf0)))) (l (o (q (a (k 132) jVs)) (q (a (k (-133)) jVV)))))) (b 169 (b 168 (l (o (q (a (k 30) whF)) (q (qXY~wgG)))) (l (o (q (qk9~jVg~wgG)) (q (a (a (k 23) jVT) whF))))) (b 170 (l (o (q (a (k 69) jVk)) (q (a (k (-70)) jVL)))) (b 171 (l (o (q (a (k 68) jVe)) (q (a (k (-69)) (v 1))))) (l (o (q (a (a (a (a (a (a (a (a qU4 (v 1)) (v 2)) (v 7)) (v 8)) jVo) jVW) jVR) jV4)) (q (a (a (a (a (a (a (a (a (k 34) jVe) jVH) jVF) jVA) jVM) jVx) jVU) jV0)))))))))) (b 189 (b 180 (b 176 (b 174 (b 173 (l jVqq) (l (o (q (a (k 73) jVk)) (q (a (k (-74)) jVL))))) (b 175 (l (o (q (a (k 72) jVe)) (q (a (k (-73)) (v 1))))) (l (o (q (a (a (a (a (a (a (a (a (k (-37)) (v 1)) (v 2)) (v 7)) (v 8)) jVo) jVW) jVR) jV4)) (q (a (a (a (a (a (a (a (a (k 36) jVe) jVH) jVF) jVA) jVM) jVx) jVU) jV0)))))) (b 178 (b 177 (l (o (q (a (k 75) jVk)) (q (a (k (-76)) jVL)))) (l (o (q (a (k 74) jVe)) (q (a (k (-75)) (v 1)))))) (b 179 (l (o (q (a (a (a (a (a (a (a (a xFX (v 1)) (v 2)) (v 7)) (v 8)) jVo) jVW) jVR) jV4)) (q (a (a (a (a (a (a (a (a (k 37) jVe) jVH) jVF) jVA) jVM) jVx) jVU) jV0)))) (l (o (q (zC5~jVl)) (q (zQa~jVS))))))) (b 184 (b 182 (b 181 (l (o (q (xGX~jVb)) (q (qIm~jVO)))) (l (o (q (a (k 32) jVD)) (q (qz1~jVB))))) (b 183 (l jVwc) (l (o (q (zC5~jVo)) (q (zQa~jVM)))))) (b 186 (b 185 (l jT6) (l (o (q (a (k 17) jVr)) (q (qez~jVc))))) (b 187 (l VWJ) (b 188 (l VZD) (l (o (q (a (k 124) jVE)) (q (a (k (-125)) (v 5)))))))))) (b 198 (b 193 (b 191 (b 190 (l (o (q (a (k 92) whp)) (q (a (k (-93)) wf0)))) (l (o (q (a (k 62) jVD)) (q (a (k (-63)) jVB))))) (b 192 (l (o (q (zzw~jVl)) (q (zS0~jVS)))) (l (o (q (a (k 133) jVz)) (q (a (k (-134)) jVu)))))) (b 195 (b 194 (l (o (q (jAR~jVH)) (q (a (k 33) (v 2))))) (l (o (q (a (k 25) jVr)) (q (qyU~jVc))))) (b 196 (l (o (q (a (k 145) jVs)) (q (a (k (-146)) jVV)))) (b 197 (l jVq0) (l (o (q (a (k 74) jVD)) (q (a (k (-75)) jVB)))))))) (b 202 (b 200 (b 199 (l (o (q (a (k 78) jVD)) (q (a (k (-79)) jVB)))) (l (o (q (a (k 78) jVe)) (q (a (k (-79)) (v 1)))))) (b 201 (l (o (q (a (k 39) jVR)) (q (a (k (-40)) jVU)))) (l (o jV5f jV5g)))) (b 204 (b 203 (l (o (q (zr0~jVT~wgH)) (q (a (a (k 9) jVg) wip)))) (l (o (q (a (k 84) jVD)) (q (a (k (-85)) jVB))))) (b 205 (l (o (q (a (k (-84)) jVy)) (q (a (k 83) jVa)))) (b 206 (l (o (q (a (k 41) jVb)) (q (qVw~jVO)))) (l (o (q (a (k 86) jVD)) (q (a (k (-87)) jVB))))))))))) (b 241 (b 224 (b 215 (b 211 (b 209 (b 208 (l (o (q (a (k 258) jVm)) (q (a (k (-259)) jVX)))) (l (o (q (a (k (-174)) jVP)) (q (a (k 173) (v 3)))))) (b 210 (l (o (q (a (k 43) jVp)) (q (jcB~jVf)))) (l (o (q (zAX~jVT~wgH)) (q (zCe~jVg~wip)))))) (b 213 (b 212 (l (o (q (a (k 92) jVD)) (q (a (k (-93)) jVB)))) (l (o (q (a (k 92) jVF)) (q (a (k (-93)) (v 7)))))) (b 214 (l (o (q (a (k 44) whF)) (q (a (k (-45)) wgG)))) (l (o (q (a (k 278) jVw)) (q (a (k (-279)) jVd))))))) (b 219 (b 217 (b 216 (l (o (q (a (k 94) whJ)) (q (a (k (-95)) wgN)))) (l (o (q (a (k 94) jVD)) (q (a (k (-95)) jVB))))) (b 218 (l (o (q (a (k 95) jVk)) (q (a (k (-96)) jVL)))) (l (o (q (a (k 47) jVo)) (q (a (k (-48)) jVM)))))) (b 221 (b 220 (l (o (q (qk9~jVS)) (q (a (k 23) jVl)))) (l (o (q (a (k 98) jVD)) (q (a (k (-99)) jVB))))) (b 222 (l (o (q (a (k 49) jVi)) (q (xQJ~jVh)))) (b 223 (l jV5J) (l (o (q (a (k 102) jVD)) (q (a (k (-103)) jVB))))))))) (b 232 (b 228 (b 226 (b 225 (l (o (q (a (k 102) jVe)) (q (a (k (-103)) (v 1))))) (l (o (q (a (k 51) jVR)) (q (a (k (-52)) jVU))))) (b 227 (l (o (q (zQP~jVT~wgH)) (q (zG9~jVg~wip)))) (l (o (q (a (k 26) jVl)) (q (qvQ~jVS)))))) (b 230 (b 229 (l (o (q (a (k 110) jVD)) (q (a (k (-111)) jVB)))) (l (o (q (a (k 110) jVF)) (q (a (k (-111)) (v 7)))))) (b 231 (l (o (q (a (k 54) jVb)) (q (a (k (-55)) jVO)))) (l (o (q (a (k 225) jVs)) (q (a (k (-226)) jVV))))))) (b 236 (b 234 (b 233 (l (o (q (a (a (a xQT (v 6)) jVl) jVO)) (q (a (a (a (k 27) jVQ) jVS) jVb)))) (l (o (q (a (k 114) jVD)) (q (a (k (-115)) jVB))))) (b 235 (l (o (q (a (k (-114)) jVy)) (q (a (k 113) jVa)))) (l (o (q (a (k (-58)) jVH)) (q (a (k 57) (v 2))))))) (b 238 (b 237 (l jV5K) (l (o (q (a (k 118) jVD)) (q (a (k (-119)) jVB))))) (b 239 (l (o (q (a (k 354) jVm)) (q (a (k (-355)) jVX)))) (b 240 (l (o (q (a (k 59) jVp)) (q (a (k (-60)) jVf)))) (l (o (q (zBg~jVT~wgH)) (q (zpe~jVg~wip)))))))))) (b 258 (b 249 (b 245 (b 243 (b 242 (l jV5L) (l (o (q (a (k 126) jVD)) (q (a (k (-127)) jVB))))) (b 244 (l (o (q (a (k 378) jVw)) (q (a (k (-379)) jVd)))) (l (o (q (a (k (-254)) jVP)) (q (a (k 253) (v 3))))))) (b 247 (b 246 (l (o (q (a (k 190) whp)) (q (a (k (-191)) wf0)))) (l (o (q (a (k 254) jVz)) (q (a (k (-255)) jVu))))) (b 248 (l (o (q (a (k 128) whJ)) (q (a (k (-129)) wgN)))) (l (o (q (a (k 257) jVE)) (q (a (k (-258)) (v 5)))))))) (b 253 (b 251 (b 250 (l (o (q (a (k 128) jVD)) (q (a (k (-129)) jVB)))) (l (o (q (a (k 62) whF)) (q (a (k (-63)) wgG))))) (b 252 (l (o (q (a (k 64) jVo)) (q (a (k (-65)) jVM)))) (l (o (q (a (k 130) jVD)) (q (a (k (-131)) jVB)))))) (b 255 (b 254 (l (o (q (a (k 130) jVe)) (q (a (k (-131)) (v 1))))) (l (o (q (a (a (a (a (a (a (a (a (k (-66)) (v 1)) (v 2)) (v 7)) (v 8)) jVo) jVW) jVR) jV4)) (q (a (a (a (a (a (a (a (a (k 65) jVe) jVH) jVF) jVA) jVM) jVx) jVU) jV0))))) (b 256 (l (o (q (a (k 32) jVl)) (q (qz1~jVS)))) (b 257 (l (o (q (a (k 134) jVD)) (q (a (k (-135)) jVB)))) (l (o (q (a (a (a (a (a (a (a FKv (v 2)) (v 8)) (v 9)) jVB) jVJ) jVR) jV4)) (q (jiL~jVH~jVA~jVC~jVD~jVG~jVU~jV0))))))))) (b 267 (b 262 (b 260 (b 259 qCf zh9) (b 261 qza jVj1)) (b 264 (b 263 (l XdM) (l (o (q (a (k 27) jVr)) (q (xQT~jVc))))) (b 265 jVhp (b 266 (l (o (q (a (k 32) jVr)) (q (qz1~jVc)))) (l jVp0))))) (b 271 (b 269 (b 268 (l jVrC) (l (o (q (a (k 31) jVr)) (q (xzS~jVc))))) (b 270 (l (o (q (zG4~jVn)) (q (zVA~jVZ)))) (l (o (q (a (k 34) jVr)) (q (qU4~jVc)))))) (b 273 (b 272 (l (o (q (zCP~jVl~jVR~jVf~wgH)) (q (jVN~jVS~jVU~jVp~wip)))) zSb) (b 274 qTd (b 275 (l XfZ) (l (o (q (a (a (a (a (v 9) jVq) jVr) jVZ) jV4)) (q (zwj~jVK~jVc~jVn~jV0)))))))))))))
private theorem uCq2 {c:Context} (h:known c (follow utA.get 60 false)) : False :=
 Gap74.udq (d 63 (d 14 (d 7 (d 51 (uL 0x324e) (d 13 Jd (jU 9638549 0x624101ac4223e00ac3c14987820a44883c04126b1bad0f1088dae6b37))) (jU 9443862 0x7510000da750464f50dbdc5ea5ea29bf50a5099eb69b4ec7504664785c669969b699)) (uDr 0x27aa9c26c8c5baae3e8c99a186db6d2af939c26c86fb)) (d 61 Je (jU 12915222 0x827a058a3d413e35f4ef69a6ee9a34d2d37b4d4d324b3bfbda4bda8514292825412f04f7c236e851))) h (by decide +kernel)
private theorem uCq9 {c:Context} (h:known c (follow (follow (follow utA.get 60 true) 63 false) 84 false)) : False :=
 Gap74.udq Jf h (by decide +kernel)
private theorem uCrA {c:Context} (h:known c (follow (follow (follow (follow utA.get 60 true) 63 false) 84 true) 62 false)) : False :=
 Gap74.udq (d 78 (d 61 (jU 3183254 0x2c30132aa720a428414fcc4ce4264b) (jU 12587544 0xac7402c36f6b1d75633c49d53bb85469b0d3669b48545638ac52151ffdf53b9789b0a64298044ab1db563808ff)) (d 61 (jU 10752536 0x25f8ded0110e52f91a044f801db512c41e237907b0a112d1a61432b7f6d6dbb8d0223e5d0bbf) (uKq 0xbc5e65747c53d36709dd137e78560002514113d4b))) h (by decide +kernel)
private theorem uCrB {c:Context} (h:known c (follow (follow (follow (follow (follow utA.get 60 true) 63 false) 84 true) 62 true) 78 false)) : False :=
 Gap74.udq (d 14 (d 13 Jd (d 51 (uL 0x324e) (uMy 0x62410199c12111e98f00563d53608291220f01049acdd6ee7248447a69735b7))) (uEx 0x27a97c608fe88c5b9b6e8c99a186db6d2afa7d608fe886fb)) h (by decide +kernel)
private theorem uCrC {c:Context} (h:known c (follow (follow (follow (follow (follow (follow utA.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 false)) : False :=
 Gap74.udq (jU 15077912 0x3ad792e9d00d168265d3a70250ccbd4a1606f3c3b50cfc8666ccc78728673666326cfb037981bcf81e219c99c08f4ba71d5bf) h (by decide +kernel)
private theorem uCrD {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow utA.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 false)) : False :=
 Gap74.udq (d 4 (uQB 0x2f17995e7a7aa6a769fae0900024da7adc93) (d 10 (uEK 0x1785d315e7d1a3c28b506bd62c69500245214fac40a84) (uEJ 0xbc5e6579e9a78a59703d75d966aa01051369e9b2097081))) h (by decide +kernel)
private theorem uCrE {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow utA.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 true) 4 false)) : False :=
 Gap74.udq (uBO 0xc06221692142313b27424028293d24) h (by decide +kernel)
private theorem uCrF {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow (follow utA.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 true) 4 true) 13 false)) : False :=
 Gap74.udq (d 10 (uF2 0x2f17995e7a69e2965c27659aa804944ca7a4d74825c13) (uEJ 0xbc5e6579e9a78a59709d966aa01051369e935d2097081)) h (by decide +kernel)
private theorem uCrG {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow utA.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 true) 4 true) 13 true) 14 false) 85 false)) : False :=
 Gap74.udq (jU 5247511 0x176f1db9eb4d62d7cb4b2e16ef565002144912069d7b813) h (by decide +kernel)
private theorem uCq3 {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow utA.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 true) 4 true) 13 true) 14 false) 85 true) 86 false)) : False :=
 Gap74.udq (uAz 0x911708e4e) h (by decide +kernel)
private theorem uCq4 {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow utA.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 true) 4 true) 13 true) 14 false) 85 true) 86 true) 87 false)) : False :=
 Gap74.udq (uA4 0x7857b3053428a6d4bc9c997cfa1227a3a18dd9e4b6cbf1a4a4047d1d16c92f7) h (by decide +kernel)
private theorem uCq5 {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow utA.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 true) 4 true) 13 true) 14 false) 85 true) 86 true) 87 true) 88 false)) : False :=
 Gap74.udq (uA 0xbb4c4f) h (by decide +kernel)
private def bKC:=tree85 d (rL8 [Jg,Jh,Ji,Jj,Jk,Jl,Jm,Jn,Jo,Jp,Jq,Jr,Js,Jt,Ju,Jv,Jw,Jx,Jy,Jz,J0,J1,J2,J3,J4,J5,J6,J7,J8,J9,JAA,JAB,JAC,JAD,JAE,JAF,JAG,JAH,JAI,JAJ,JAK,JAL,JAM,JAN,JAO,JAP,JAQ,JAR,JAS,JAT,JAU,JAV,JAW,JAX,JAY,JAZ,JAc,JAd,JAe,JAa,JAb,JAf,JAg,JAh,JAi,JAj,JAk] Jg).get (rL8 [(uRh),(uLX),(uFC),(uOf),(uEL),(uB),(uDq),(uO5),((fun t=>jU (t%268435456) (t >>> 28))),(uVt),(uKF),(uDg),(uI7),(s 7 8 3),(uFS),(uC6),(uQX),(s 4 8 28),(uH2),(uG),(uEj),(uEF),(uJA),(uMM),(uAR),(uBe),(uK),(uZJ),(uKc),(uDM),(uLb),(uAc),(uE),(uPY),(uBy),(uAl),(uEy),(uBj),(uYg),(uD8),(uKM),(uD7),(uId),(uKO),(uAB),(uEx),(uER),(uVi),(s 6 9 16),(uEm),(uQD),(uLh),(s 8 11 4),(uZB),(s 8 9 3),(uPk),(uaC),(uQw),(s 8 10 8),(uFL),(s 8 10 6),(s 8 11 6),(uBl),(uZK),(uNt),(uDe),(uOg),(uXG),(uCo),(uCO),(uGz),(s 8 11 5),(s 8 10 4),(uPB),(uIS),(uFz),(uBD),(uMW),(uSf),(uYx)] (uRh)).get (uRh) 9 7 7
private theorem uCq6 {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow utA.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 true) 4 true) 13 true) 14 false) 85 true) 86 true) 87 true) 88 true)) : False :=
 Gap74.udq (d 89 (d 90 (d 91 (uRh 0x67e0cfc190197867e43855233f134f3988083ad9d19933083360d8e90c0326300c899319f5351c1a38c4) (d 92 (d 93 (uLX 0x31c7c6e667a1fc840a2278b86466431a407ce62929910e077f6f924663d513e3cd3e8e94) (d 94 Jg (d 95 (uFC 0x9e2be27e3e535879087461e72287a5908f6872434875036bb47e47a4a2521f3268729f48f8e94) (d 44 (uOf 0x4f83c6947dc412dc6316da936c4d26c863d9ba4a73a48e024985dd2336d294738c90) (d 96 (d 97 (bKC 0x1888ec6679a0ff85ac860e896b399fd80d98b523a4e68614336db36ce5ae665980b52c936de2407e6360588930f851d4451d1b318316602b340ddf51304f53785a1b99080a31aa0385e23a63dd38b922cf2e99b23a888bc2bd64d83d3ce72be38aff01904e07) (d 100 (jU 7379484 0x9740ecdc4ab48c49e23a9084493a09df14702601300790f29f2611bbe4) (d 10 (d 101 (d 102 (uVt 0x6f1c53bb47550955a3641fe085e2476800f232ee5d7c8c24b) (d 103 Jh (d 104 (uKF 0xdc1bfac43c64bd141a497b89f501073c4bb698c79c9b19fcf20f0e3c83be39325e9e2a3025d320f1e0f4638) (d 105 (uDg 0x63469a629061402042673262404820) (d 106 (uI7 0x708a0b74337b915196e821725bcf18cd0e2d389b04046333f32190d66ccb78ed279b7) (d 107 (jU 5347869 0x1b8e146f2bee3c9bbd38f4725786247983f22b95d12c993a72e0d0a3e4) (d 108 (jU 10557980 0x5ff8f9ec375deb9c42787ae4fb93d741385fe9f383d70f5a1eac41b5fe4f9840f9a5fe8315ebc3eecf5c5ff1c4) (d 109 (d 7 (s 7 8 3 0x81e387) (d 110 (d 111 (uFS 0x17bcd39f2d225a2f439224d29160349f9648ea59fa123d0) (d 112 (uC6 0x587f0bff2f450973fa49fa27c9919c649daf1e959c923246011e04cfd313e7db813) (d 113 Ji (d 114 (uB 0x42118dc) (d 115 Jj (d 116 Jk (d 117 Jl (d 118 (uQX 0xe1feb6766cfd9446bf93f3e5c9a4f55178e94ba6424d4d9b4a13d80467c13f46e4d51c13) (d 119 (s 4 8 28 0x60808f36d12824212114503062601132131025613132605b2810436d) (d 120 (uB 0x405b899) (d 121 (jU 7346844 0x2f2fe0fa165ccd9e8c99e4094f1480c5aa4e8d94e90a2eaed4a90d40c0658c93e0169dbc64) (d 122 (uH2 0xfb1b1fbbf73c66a34fca94fa699c9a1c807f3c9c9ce93269f73848739e8729020f10d26929f8e76e213) (d 123 (d 124 (d 125 (d 126 (d 127 (uG 0x100411cca6b3) (d 128 Jm (d 129 Jn (d 130 Jo (d 131 (d 132 Jp (d 133 Jq (bKC 0x10c43910449142006f0cc020cf45a0f7734756747a79c2f5f4f3748e70a38a241712073fc14651ac08e5c3cdd3d1dd311dd0188687c4e11d18469007826c070bd1c47920489244992a942549625c9ee09eeb9eb47cb748be25f26b53b9c49dc9eb24ed3d813b475c93b4625c8da4181626a9aa77472772e14335322d08e982649a26c9c2749e2453e5014246a88a3290a5298a72a0400ed1980419ea92a8ab225585695c5790ab02c4b2205665a1dfefcef8ca239df33ab628f29abbf214349e53ee64f5d732372313b0b9f558ab55214cd49bea5028e6c605511c7edd642af36a1391c322425114569a1048908243564c4c96145f8a3d401b59bc1406c704711cfa3c1f975ca57bba92791d44511215d36028424555cba4d4b885f4470335cde0a236382208e79741e37bbae657bbb72791e9189212bb10a451aae5d8b884bf11c0386d2e6f0509b1c110473a97c70ebb92bf88e48af223c48f25e90127e187e4d5b267d12004c2711da111c2030cd8e88e239c45c3f59cf11e319fb6879b49177f4fcdf12ca3e6127787c9917c9c215211ec7b28423e62045b893f11df4844789020c6c806211d98c499b9e7b57b6473c8fa63d95a2dc24594b39dc2d96d4c4dc47521bc1446c684111d640cbc193374257ea0432cc5848d2328a86e9a4020879d35b4c4fa042e71a645c93d402a05540542c869a691d7337aa102806c6c6811dc3152d1e9b23cde9f58cb1a9e5b93903564e69b2c9d3863264c94c9a191f0a6f3c83ca9b2b9391d93379e502806c605e11fc1f2f5ca57bbb92791d44511219d76028424559cba5d53898f888e06739bc1446c744411cda6932985c2fdbe684d2ab528d02091d349b1080a12083fa38715074a0a69288e9288e901466c7c4611e0027cc72cc0a31cba592a9f0c031e7fbf0e8fe4c2a3526418c0a53f568485f8c04ba5d0d012c30a064413b05028261190e4c8320525b9449a4922cee277e7f948e5d6cf3a47392f3327724ee41002c49dcf29ce988993b89d39d34e24e04f1b3a33aaf21e66f2679d09d37bca0c8579047b005abc8262888248424280524c40b25a1014e391a8c45a5f))) (uK 0x807c44585650)))))) JAI) JAJ) (d 125 (d 126 (d 127 (uAR 0x80c80318b3) (d 128 Jm (d 129 Jn (bKC 0x41106807c44585650030d74210a4310e44112450801bc3300833d18469007826c070bd1c47920489244992a9425497083cab67c323cdf68a5d4ad710255c618ab6026acb68ab2986a9b02c048a02932895c8ead0091ca20a07ba60992689b2709d278914f9405091aa228ca429ca81003b46601067aa4aa2ac895615a5715e42ac0b12c8815996877fc7ca239df33ab628f29abbf214349e53ee64f5d732372313b0b9f558ab55214cd4b1df53a940a39b18154477edd60e02af36a1391c322425114569a1048908243564c4c96145f891d006d66f0501b1c120473ea20f163d732bdfd493c8f48c6915d36042c8d572d9352e22fc4700ed7378284d8e084239e4783efeb94af77524f23a88a2242ba6c050848aab9749a9710be88e066b9bc1446c704411cea29e0470f03abfb0895f23c3a04e4a11388846e4a72805899e12371a0442b33b199cad82789018eda104463a2b88e71161f59ce23c467eb439b122dfa7cde2528f302770f4791c84901e8303a5008f370456a4f88ef4808f740729b20168479ea4f4dc26776af5a91d148e150e40090e7764864fb5821c21a10b8455a81c05ad2a03824154391c866f2a40901b1a178473e0fcbd79caf77b993e47d31c541667aee14481d6797605876a78166433311d01ee791e40611b1f13c47369a4ca613c2fedf5a19b2b5b4b1b03054766c9b894513040fec740434ac1d960b344b11d52c47640621b1f138478009f31cb3028c72e964aaf83f3d7f7c4b8fd31552cc6590c414653dbd2388141de51269248ac7f18ffcf92568e937b3fae5f305d9bde4b0f20080922587924ade3e6370dee27af8b0c8890decda6263dbd71f5c6f72bdc3050305de0a67dec2c337e0a83e1ce41dc6f3fe8d4a71a446b3691be09b3071de3cbf604970519b140c44728f3b957a3ad3cbaf4e79293ca30c98e263fe2894570a4b0e6d391da723b40f4df1c8d5422d14894425f)))) JAI) JAJ)) (bKC 0xfc4c9fc83083819d53a962801c7fa10b42c4fad8663638f78edc7ac9ac5ad4e2d1cb869c68d6ab286cc99ba35cb05012980f04756aa54a0d)))))))))))))) (uE 0x80437c6447))) (uFC 0x9e49f9d7e7e8f0f210e8c3ce450f4b23e687243487503bbbfb7c927d587cc9a1e7d89e52730))))))))) JAP) (bKC 0xcc338de388e6328c74b715313915b03108b4b71072b716715b6d932d45b2163e8ef65b64860d296dd19ccb536458c18d461029006705c11e24862424df14204d48990a444ccd188c6bd450669108c9d7566bca214446bd0933aa44e4d36686bd2714e625028e06786011c7879e5153f975f25b54c720a13a298e534498d3c3aec35bf11289614e28879df4b7c96fd2d3894d704c789a34e24c7adc2dd4b506847c6ee64fe1da7cbd917aa4f90508d149f2d2249f7503cdb74571c12796e1ff9b7990b80d907aa4fc69124f249f3cc89c49cc5d06545f1befe54f5d7c96d498e414274498e5340c6fbb0cb7e11364f0e4dde8c6e110d9df45be45bf4b4e2535c098f1348dde04c7adc2dd4b5031068787311c44cc5bbdfa33ce149dabd910597646c22a73c4eb9f012d0953982dd9379f93ad134c9d693a0c547eca5844b765d884eb44f1279a7506b43d720d)))) (bKC 0xcc338de370c6129fd489c38a96c4195b1662b5b61942342b40c0973e8dec6d8cf6d1989815a9b1bc24e68604d11ce2398e83a8f03e9826c1f865028787fd5a7f4effffd501e3c49c9f22b62f105b958bc5dfe2b176a2492887858b89ae4962e422e12d3ad124688634432a2491f20eeb4968d0b1795a7d562e0b4f0787f54491f9187c8d4f9081ed34444e88eb58e174cfc3ff3ad9947c7273226b52f3b082a532e5d3a9d8b8b6fa1eb80711c5f7060921e120473f90639168277e1f86361f892d455b3a43b2cef1080498d8473a3dd1fe9c0f3ad3a66c01d88c0e9de1856d840a42316154477f871ecf926f7364891f48e71471d98d194691cd620e076711a4ad8e8fd46078ca11f40611b1e1344719e6cfd9ced3ea633a47b71072b716715b6d935b12d25b2163b4ef65b648604c45296dc8eb62ce5b2471841595f4210c3281431d94c4e48c422d2dc41cadc59c56db64d6c4b496c858fa3bd96d921834a5b746735b4d916306351840a4019b164475aa1cb41c8b1ccc68178629061402042673260424820080a756a85d2c1bb5eed964708f903cb091a7c69720216b5025f7e03e04e9bc3555ce454a604fc3ba9f24cf247fc422fc6117c4909ccd76f88a4f918420632cd7c6bb3fe909be86bb7894a7a97b43ce9bd4caf6e20e56e2ce2b6db26b625a4b642c7d1decb6c90c0988a52dba339ada6c91c6104d51c4728fedf38d3238bbc4196f18e2dc48a7736e2249b91621016bbeeddc8a01c018211778a366e9dc8e510544fc2a2e2f4ef32ad2313cb99882741fda1720991f2615a91c816a6e0a1f98554e56911a688fa467c214247e8ef1ea0d2d23a660d4206297ee73be911a689b48df0840b3071de3cff48e99832b854938bcbfc3af9954fd0993f311f8a6074584ca781f2127f29c14cc2473f911f23f247a0384d4e89423af40bfab9e0ba7d22545ad0498623007faa74350e0a335221588e37)))))) (d 94 (uAB 0x812355584266213d) (d 93 (uEx 0x9c6537938ea784e69391579929a03ea75e5c259a5fa36dc93) (d 100 JAT (d 102 JAQ (d 103 JAU (d 111 (uER 0x13df77598f7268e528e93706d2550aaa400f54f6ac0932a5d1bea21b893) (d 10 (d 101 (d 110 (d 113 Ji (d 115 Jj (d 116 Jk (d 117 Jl (d 126 (d 44 (uVi 0x5f1dcd067847fcd1565246450ad1c906184e551a7270b4f94719142945054b4) (d 127 JAL (d 131 (d 114 (d 181 (jU 5315354 0x1b1efc9f72921a5e8f37b5d1e705ca4b92d2ea1bd1c10104bc8eb9bc4) (d 133 (s 6 9 16 0x57a4918868d30a20c14010104c7281059840) (d 134 (jU 4266772 0x10137595d6917bd30842c52c81bc1c0415e47c97) (d 135 Js (d 180 JAV (d 124 (jU 5315356 0xfefcf77ae4b482f2f4793de3960b94d648e5122ba6704c00988791f1bc4) (d 137 (d 138 (uEm 0x2008057021490) (d 182 (jU 4264723 0x6bb5d1bcad72570209ac827954400fd65eb238c43) (jU 7508763 0x395fab2aae1db83d1c4f5e4b5dc3fa56a21c547b642ba02588a2b476211cadddb84c27a4b))) (d 182 (jU 10724122 0x33acf9a5bfbb1818eed11310a2226464110c89cb082f04b0a204c8118e6c9a27160160244f844e22089b8a27d) (d 183 (jU 5317527 0x2e0fc3f2f33164fcb42c6261c25869840e016c2f2418089400) (d 184 (uQD 0x370dd1fc47d22359b48df0840b3071de3c3fd07ec1097) (d 141 (d 142 Jv (d 143 (uLh 0x8046da6d322304d04a3108cc0c6122290061311009020) (d 185 (jU 4266769 0x1f4fbd3d6595d6915a5a3c12644013d14c7897) (d 147 (d 186 JAW (d 187 (d 152 (jU 7512855 0x6787d852c83e6c2994eac1011818996c96250a2228f04d6c4a12896f11ef215bd) (jU 10720031 0x41f33a1ddbcbef1994f3f2fead2052d2642683c3ffa53e16258df0fc9b0ffe4a788c14fbfa1647be0b2ae7fa2e0b84c583c58)) (d 156 (s 8 11 4 0x43d21482910) (d 157 JAX (d 123 (d 188 (jU 10722073 0x9a7bb3ffbe4b334cadce9e41025b3d3dba78b01c49be4b5ce7274e33890349857be2b02f8afd3f67174e97) (d 189 (uZB 0x1e0b1f9fc74afd9fba1e934d240d191e96015c71cb046fc5fc6f) (d 190 (jU 11803551 0x413856f11d37e77213d9a8827579c828738c19a08cda888a138412ff1412a024d0617a426484c889088104c20990624df9048442b904c) (d 158 (d 7 (s 8 9 3 0x47f2d07) (d 162 (uPk 0x26f7bf8ce8713c60281b11c4330) (d 191 (jU 4236050 0xf73e32bf93f3a7f24314b5441c159ec1947) (d 168 (d 192 (jU 12886812 0x9a5ff3eb3cce8f1b1e6646fd16fc43e22df9dbccae32f382de11e8ade24c0f55e6ae317985e625719098826216fe2de22f18ab8e04c4) (d 193 (d 194 (jU 6431641 0x2783bcbf07d7e79afa296f979245635e6fc24d204129bc3e52028c8cbe6d444) (d 171 (d 172 (jU 3154834 0x30317cb5aa4469b2248d8210448591ff6112f) (d 195 (jU 8561559 0x305bd9f37fa6a5267c400418e7cd9e8e031426367899c99e593ccd303979f867899ca6d) (d 196 (jU 7480089 0xdf08739d3f0f74593f4fa73384dc444de366f09b93880966b037db789a09c3436d) (d 197 (uaC 0x1b86fdef3468b406e47e25e4e12f9b0e85c161231f210bca6130e8b40c466782dac4) (d 176 (uQw 0x675399fde527e8657b79001ccdbdadce4d5b16e4be96eaa4c030ed8af75b791d6e8a830188fb0) (d 178 (d 179 (jU 3154835 0x10133c36aa4469b4408c821048858357a112f) (d 198 (jU 6398872 0x2e4befcdf663e345405d17970af92e343c05c49a84b0b0d150222697d44) (d 199 (jU 2108302 0x81a7f5899d1302801862204600) (d 200 (jU 7445405 0x1dc1381323fa0f619c5c8f2f5c47df125c05dbf8e9c9906170c0fdf204d47cb6e443bb0) (d 201 JAY (d 202 (d 203 (jU 6364057 0x307e07eaedca4868bd0f2bd97a5ca45c8b45d465c4f4901045e23971bc4) (d 204 (d 205 (jU 8528791 0x5d8104345bd9f07c564fed521040cd0a2ba660e0232651227994598e679d0945482cc0) (d 206 (jU 5348245 0x2e2fcfdb3e69505e5eb85f5cd1e65004f62c69504886fa4) (d 207 (jU 4201367 0x2177f920c65a336d62852494aa51bc9115050ad88ea4790) (d 208 (d 209 (jU 3183502 0x385de19c870262409c668318837) (bKC 0xd24006a96ac2130d381eefb4cd4354d635cd8364da36c400df236043eedc374de37ce0384e21001ca5ab3ad381ac7b8ce4394e639ce810054ba0e204ca489022f7ba4ea61a2bce53d2f479bdaf170b92d2e4b4ba81bcb2b82c072de11d70bf88680288e0d08423bad0031a81c569220e07bceec3b4ee3bcf04007996ac2130d381eefbc4f23ccf440603ce16635e8982148a109060493111f02a0a018120985c23bd4f63dcf83e4fa3ecfc3f4fe3856ff5592c27f3064018520483223bfd00386e17e67d98f8d1501745e5c2be4b8d0f017126a12c2c34540889a5f51018690604011d0131e1b552234da204641082442c1abd084bc0c0904c2c11c40c4fd626744c0a006188811800080b0382211f70df2be68d1681ba2f270af9b0e85c161463e421794c261d168188c45efe0b6b10188906c4911c70d0dfa74e2411128103011488118000c2b0402611cbe0be27f9c7db8b62723fe251db331c0e798900420c6a9c2c09e6cee9375801888e5c4511c51a98f3c2b7ae37b5e2e1734973497481be8ae28034b78475c1f90281014670644111f20cd31db99326e5207900054cc0f681e7603fa69920739c903a9a43015e98f60a68cd60784740e25c28e70605811c4020ff3233e944f050c001094e400ab40c2b03c2711c8f8bfc0f3783c2233a7324057ce90103f932b1912687f3903248223245a426173a9c29ca8f88f86529bc3241115d1f02406e706611f81607ef37cc088a006a28d081c7210614090000c2b04c2d11c42c9f920c65a336d62852494aa50de488a8202cad847511e4010070603911cdc37e2fcd1a2d01b91f8979384be6c3a1705848c7c842f2984c3a2d031199e0b6b101c8906c4b11f07a6eb5778aeb48adeb2421641a2fde23c25c1046e402c11ca03dfbc6c4d7a226503a162c918f22b40c08e3c2711c858ef2418cb466dac50a492954a1bc9115050ad847511e40100705c3711cc0fc378682890624259212e60a141060870a040a240106009a10144906c3b11f4dc1a6db7cdd07ef6f2e46a1da9b840402e974c1268d1805db25cb319874c20c884c45db1b906e425dbc69b14da57fc576f42d28e686b11ec2fc1776ae54942d2faf5b4b05e547ca5ab2404f717151b05024245e2dc9018870684411d8019e1ff914a219c2001a5d0099f191cc69b533420ab0342f11e0065a0342901486084481475d03c7ecdc2110a810300948811800080ae3c2311c6e1bff7cd1a2d01b91f8979384be6c3a1705848c7c842f2984c3a2d031199e0b6b104471c603f0b57dea5890563c5848102c203577a248104ae402c11cd81bebc11f2c90967120437c2082842409e72cb884bc1448e4c3311e0767d626744c0a006188811800080ae382111c6e1bfe3cd1a2d01b91f8979384be6c3a1705848c7c842f2984c3a2d031199e0b6b104471d705a8f5cef0cda592589021a34308481072d66fc1048e482f11c67833e9e513f4315ede4007336f6b739356c5b92fa5baa9300c3b615eeb6f267cb7454180c23ec020a6e685611c6e1bfd7cd1a2d01b91f8979384be6c3a1705848c7c842f2984c3a2d031199e0b6b104471d4124fb3bc36aa455220464c8a212041ad467c0c08e482c11f3819f2f944fe8756f1000e636f35b8e46ad45b897c96e551300616daae5b7c2dc8a418068d8020a8e645311f06f1e7248834bd71bdaf170b9a4b9a4ba41be8ae28034b788eb8de101466e643f11dbab032059d7d728e4b4208ad1ac6dc6b0564f2cf736e22d36a161361dda10647282008ed8cb1db2bf88fa4468b652a37c2102cc1c778f0ff423a12e0a337281b88e81c1f66e108854081804a4408c00040571e1188e607f03f57b71448322f21e2bccba971445c459172865e512008117c17d080c247322188e5f)) (jU 3154833 0x406e79c2ccd7a260881a02e84892463c0ad))))) (jU 5315482 0xc36cf394f4bd1e6f6bc5c2e4b4b92d2ea0de595c160396f11d717f10d0))) (uEm 0x201330b5675a7))))))) JAd)))))) JAe)) (jU 11838231 0xd610b517fadacf2b1cf66851637f34d0840c2d08da0a680b081680a543541ad47800d2c4d0a1a0740304039))) (jU 7510804 0x29d6edf675357dc7fb8c48a3116f1fa0d7c20442b311b5db8dcbf582097))))) (jU 10722076 0x19cffce8b9939d9fd7e903c810276607932281e0303b25f9207240d2075006f7e20c1f81939ab03c8e81cbf9c4c9b30))))) JAc))))) (uZK 0x3f2fbe0f49fa3fdeea5147c9f34189e881a0ac117cc5748511022380))))) (jU 4268820 0x7d5ef6bd69fad3f48b190aa10380b609ab0418481400)))))))))))) JAc) JAc))) (d 257 (d 44 (jU 5317661 0x1b17ef87fc63d0044c9870a44c909608b0a29300042241304003468445d04) JAa) JAb)))))) (uNt 0x3e2ffe71eba67c93d4e4cb23972dc666f92cca3f267a69ce7f1a7)) JAP) (uDe 0x14131081898240e0d88c0609898262610f4c2c03004c6b88639048614)))))))))) (bKC 0x1785d1906619c6f1c46e3d4ca0519fc67e3302ff13790a0e453799a24ded60ee64dccd226e931cc77ddbb91939aa9be4d326f3b8e70cea65028e06705c11d6a731d075404761e07d37f7eea3c6f2f03446ec528d9369c9c7e95dc46d2e91b9d13dd374fd2d38df9bc27098dc9c50f46e5849c94d0b0239f9f82f1c17c3c0f0fe771983ea88a222d29d3b008941a0aa72749d582d3a688238182349c23e80c238422908e6c1c8b414799d6f83faaa2637af72dad1e40069147dc715a69ec8e31ca3a9608813d476b4049ad447cdb68e1bd6a049cdcd0b823be677b6eb2fcda90f4322425114669a105890c203664c4c86144707228e42d006e6238e0280dd009c23d8ef433dce115f53470d49268884bd051820180e090542393e1ccfb0c8d572d90916ce46ccb746316200d8967d16b7381c12dd9cb7327645bb788913a02dc4c80e17d8e2ba709fc3fa6654622f768822da33c5b09346cd4d06c3309b18a1120cfb6cca614c49ca283238a9b411db236611e2a049ce0f8d0238b0ed78bc5f98f8567a2f8ba7c325c6b959c81c8ace498e13d446b0265f21383013f6a8cf64f32a2316a32fc867e98d64990615ed479100c49c1a1c0470a8441a095eb2572c5360d28081423fcbf5630aea2e10ddad9a86f51fe6811198ff243651fd10da33514d1fca3fa47f0af551cd96c817f421b63fc23a3fca47ce4f9d96cc0b19c1d1d0472d8fa37fedc7eadf3f94bf74fad2ec82cef2ebd19bb35d8dcc1a2cd11225fa3f37c13062129d11c473296bf83e5c5f9dc644727c8f43d288a212369d3b008941a089969c9d27565a6890fa0669c23e80c238422808e53e8be728e3c0a3f5bc4196f18e2dc48a32edb8dd26e6484405aed97c8c9f01c018491378a366e8cb8477c8127383a2f08e2c3b5b45e581e1e94451112b2042110474b812304e5411c0c70413d30010470703c11e755d4c33d3fc59fab71072b716715b2673d935b12d25b2163e8ef65b648604c45296dd1d6d3651c6105287e96f3c11ec928fadc412dc6316ca33a4db1349b218f66e96a48e0241316177476d29473904885c023d)) (d 94 Jg (d 93 (bKC 0x1940a33f8cf826f0bf94de93790a0e453799a24dd4d2ac1dcc9b99a44dd26398efbb77232735537c726f3b8e70cea649988bb27ad4fa37ef974fa2cdc5e8dc2f01a46d22a8d88ab4c2727d5762350bc8d8749cba9753ead31be6cc29858da346cb090129c174472e192162087ee75cd5bc3f7972570204d6409e551001fac5eb11c2582089c986423b63fb6c78bce0a22b1f4127208472e1e712e062924a6488288dcc06a239c8b423229e19f83d8e727e198d1908f0cf900214d4c8c9c333fa02925d866886490c857492d24960c603193318c86794e63098c886acdcb8d623c0903410fd605d27be96485640222c22614504000ff5dae20c10f04124130c847aed134910e02a474b82144049221703a3f7c96c2d7fcd811c387a390a08888123764ec0110810888e1d8f0f1599c49d400cecde2046f957e398ea92d633a33f460c882306738e01328a7d1d0c0238b01282181e1da9f23847129f6730659b60453ede2cc5e1b) (d 100 JAT (d 102 JAQ (d 103 JAU (d 111 JAR (d 44 (uIS 0x168f1e12899f0e0c8491c192bb3c057532431e008c14b367b1b6a43fb2cd0d4e0e15d92d13c020808e57cb2871) (d 125 (d 113 Ji (d 110 (d 101 (d 115 Jj (d 116 Jk (d 117 (uFz 0xbc2eefb6572d225a7c6788450cbb8ea72dc97) (d 108 (uBD 0x4fc399fb1646d5cb721916e731b596f4638b52d258fa36b79c4010c496f40180a5bccced45bd1c04) (d 126 (d 127 JAL (d 131 (bKC 0x3920a87a0305681fc49efa592159e24282241058807fab7c412f04124110bc475a20a4396c5c11a3eaf7b5ebcccb41c91632154207016c1356083011290ae7f4711e5c9265df137c1e33c1d0799d23e469214e882246766a7a35c4ed55d2282981a6bf4520fd07f2189bcba24651193e8091a2464f0a39b1d1a0475d1764e20c5f950b15ef97ddafb19e7e8f1d75a4e5444ecdd9b1f022443250b5707071b2b5765f897cbc4f0621b1e1384760a0b15be5bd9d0be2cc8a42204c92dc20e2b75690d6c40642f1f633d21110f48e449191ad88c83a4045122a42908e645d11d84559d2ac311072c0b2395668419411ec8483b04082910045ef84992690ddb7a7d9f88fa4469a48308c7cb1a2830809fc79c18bf50a4e1425c1c66e583e11daa6b1ae87a02f9cf5e665a0e4d09ea991c2071c26ac1060225208248281708edd3009ac5e86c1635d2a2420a2891a21bb045a04408b091042c39b27d811608b0bb04189894220a043d8d0a423991684786859bf520f7e0fb0cf3f478ebad274a966ecd8f8112219285ab83838d95abb2fc4be5e13c1886e744e11e1c39c7520f7e0fb0cf2f3b8eb7d230fecda9b1b11172112250b5507051b2b5765f041ff9784f0621b9d14447f77f7c175bcbccc5a0d4f0d0a44919c2071c10f830112905123950d4476cb347bbebcfecb15d6a962b38b4013e32be081371c1308f0a478bfa1a409544901eefc2cc9430bbdf78ccc7ce83d6b19d3fda513a891004bbbba2652ba8d2ba1748308c05c75c939d707e9d1772cd2e8dd2ba35c2794f09e127373e3508e785d6eb9decb15d6a962b38b4013e32be081371e1408ef933a0667f5fca198e06c75456306884306e73809904ca7e3a3011cb0250860ac70794fa388e453e3318359837810b5a53e370b3939c1a84737a9f79bf87fe3488d66d237c2102cc1c778f17ec10970b597b0d80192bc33696497240868d0c2160e5b4619f04123930b84767fadd37bdf16c6796f9952594ec4148ecc7466d104cb115d11d0cf22914d0cbed04a9634121fcb21db6788e9251282425b496c4f0a41b9e1c0476f85e9ef770fe8e548454b588fc084f091ad00323ae2e2fc8c10970721b940f4473d7f7f3ebcccb41c91632154207016c1356083011290ae7ff0dc7af1ec90722c709e89d67080628e10f83011290aa7f60a77dc2cc978744c00841084892463d0ad03023910a847f8def99ebcccb41c91632154207016c13560830112904123950c8474e853d1dbb7fc47d2234d12948cf96345061068ef1e1feb61425c329bdaa87a4290522005b4ec9260378bef97e3ff1a446b3691be1081660e3bc797ec112e164ee373f0f9f2f97998b41c90b190aa103805b04d706022520a2462a1a08ed9689be9f4f4f71fd1ca908a96b11f8109e1235a006475c5cbf23044b8390d8a07823bc1fbf5e665a0e48b190aa10380b609ab04180894820914a860238f4a65bd0fc47d2234d12948cf96345061068ef1e1feb61425c309bc7ddf753d799968352ac61a148a210380b607fac20c044a41048c583611cdfefdd0fe1ff8d22359b48df0840b3071de3c5fb0425c2d65cfe87af61efc87db13b3f412af272b8541e2b3b85c462203984e4372786d2a2914a41888e684a11d9a5f) (d 271 (jU 5350426 0x1f8bf63e20f7eb8887848792810089f0a4e12044222620ab7e18530212d) JAk))) (d 271 JAj JAk)))))) (d 10 JAP (d 271 JAj (jU 10755098 0xecf53edc19efd1d990506f17665351d9aa7290e7b06414b4d25db71b752d38947754d3ec6b70b752d25b1)))) JAf)) JAS))))))))) h (by decide +kernel)
private theorem uCq7 {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow utA.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 true) 4 true) 13 true) 14 true)) : False :=
 Gap74.udq Jd h (by decide +kernel)
private theorem uCq8 {c:Context} (h:known c (follow (follow utA.get 60 true) 63 true)) : False :=
 Gap74.udq (d 84 Jf (d 78 (d 61 Je (d 86 (uJe 0x5f548952381645cd22e92b247197662d6817b7) (d 271 (jU 11801625 0x5d3dc6beedd389ce8387649ce5f02794374e5d3aba75d3c5d20b96483f289505562ac905d41705d39c1b5d33581bab1) (d 272 (d 273 (jU 3183628 0x71ee775c2310372077a9104f) (d 88 (uA 0xbb4c4f) (d 14 (jU 3187722 0x7c7f863710415fb2612e) (d 274 (d 96 (jU 6398996 0x17ec7efe5111509712e802cb465c11583851a34b0b2bb8ee) (d 275 (jU 12917786 0x27df75c3f119c93ee401066493ee01909f467d49981f333948cb139467d036192f03f7cd10b042c2171c8c7230bbc1bd2f077) JAl)) (jU 15047709 0x131bc4c6f2e4d6dcaff942fe931b907e0f4c0178a63710bd0e495d5165e0e4c59fa948da9915826365f0b15ffccbc13fe78fcf2392a4c6c0e402636caff877))))) (jU 11834397 0x93f27fee369f927d04846949f48203e4e13fe2929ff595dd0af5893962249a818332992981f4ff127c0f4889389f893a2f837299))))) (d 275 (jU 6427671 0x5fbfd7ce97b66c0798b0e03cd193360c1db830c902093c787073) (d 94 Jg (d 61 (s 4 14 20 0xa12bfa10101462fea15612f8a341468a34246888d2499cbe22f84591166bfa70334591) (d 272 (d 14 (uDc 0x8a62226740344122421f4f682e) JAl) (jU 4232210 0xfb1de13bc5d27207d614135a796481fac3fa984b))))))) h (by decide +kernel)
theorem uCne {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39:ℤ}
 (r0:weu x28 x10)
 (r1:wdV x28 x10)
 (r2:0<=x29)
 (r3:wpb x29 x28 x35)
 (r4:wk6 x29 x28 x35)
 (r5:wdf x30 x10)
 (r6:wuj x30 x35 x28)
 (r7:wqZ x30 x10 x35 x28)
 (r8:0<=x31)
 (r9:wiO x31 x35 x10 x8)
 (r10:bZx x31 x35 x10 x8)
 (r11:weu x31 x21)
 (r12:wdV x31 x21)
 (r13:wpJ x23 x32)
 (r14:wqA x23 x32)
 (r15:web x8 x11)
 (r16:weQ x23 x38 x12)
 (r17:we7 x5 x13)
 (r18:we7 x4 x14)
 (r19:we7 x7 x15)
 (r20:wwy x2 x3 x16)
 (r21:wwy x23 x38 x17)
 (r22:qna x23 x38 x17)
 (r23:web x14 x18)
 (r24:we7 x13 x19)
 (r25:web x13 x19)
 (r26:we7 x15 x20)
 (r27:web x15 x20)
 (r28:0<=x8)
 (r29:0<=x25)
 (r30:wnY x8 x25 x33 x37)
 (r31:wik x8 x25 x33 x37)
 (r32:weQ x35 x33 x23)
 (r33:wed x35 x33 x23)
 (r34:0<=x28)
 (r35:wdV x28 x35)
 (r36:wgw x10 x26)
 (r37:wdf x27 x29)
 (r38:wgY x37)
 (r39:0<=x39)
 (r40:who x33 x9 x0)
 (r41:wiS x33 x9 x0)
 (r42:weQ x1 x9 x24)
 (r43:wed x1 x9 x24)
 (r44:ww0 x35 x28 x10 x8 x2)
 (r45:whN x33 x23 x8 x2 x21 x1)
 (r46:0<=x23)
 (r47:wdH x37 x32)
 (r48:wdf x37 x32)
 (r49:0<=x34)
 (r50:0<=x3+x26)
 (r51:wh8 x23 x38)
 (r52:qbX x5 x26 x8 x2)
 (r53:qvm x5 x26 x8 x2)
 (r54:wlJ x6 x33 x23 x27 x8 x2)
 (r55:wmP x6 x33 x23 x27 x8 x2)
 (r56:wki x4 x33 x23 x3 x8 x2)
 (r57:wk9 x4 x33 x23 x3 x8 x2)
 (r58:wj1 x7 x33 x23 x38 x8 x2)
 (r59:zbh x7 x33 x23 x38 x8 x2)
 (r60:wjW x6 x5)
 (r61:wh8 x5 x6)
 (r62:wfS x4 x7 x6)
 (r63:wfS x6 x4 x7)
 (r64:wdH x23 x24)
 (r65:wdf x23 x24)
 (r66:wdH x37 x0)
 (r67:wdf x37 x0)
 (r68:zjT x27 x34 x33)
 (r69:wdH x38 x39)
 (r70:wdf x38 x39)
 (r71:wed x23 x38 x12)
 (r72:wdV x5 x13)
 (r73:wdV x4 x14)
 (r74:wdV x7 x15)
 (r75:zfY x2 x3 x16)
 (r76:zAf x17 x36)
 (r77:wpb x14 x18 x22)
 (r78:jOj x19 x22 x14 x20)
 (r79:0<=10*x26+(-7)*x27+(-1)*x34+2*x8+9*x9+(-7)*x33+4*x11+10*x38+5*x36)
 (r80:0<=3*x26+(-1)*x27+(-3)*x34+(-1)*x8+2*x9+6*x11+6*x38+3*x36)
 (r81:0<=23*x26+(-17)*x27+14*x8+90*x9+(-51)*x33+14*x11+161*x38+10*x36)
 (r82:(0<=-1+x24+(-1)*x39\/0<=4*x24+(-1)*x33+2*x9))
 (r83:0<=-1+(-1)*x26+x27+(-2)*x9+x33+(-2)*x11+(-2)*x38+(-1)*x36+(-1)*x22)
 (r84:bZV x20)
 (r85:wn7 x15 x20)
 (r86:bZV x17)
 (r87:wj2 x13)
 (r88:bZV x11)
 (r89:zdd x28 x10)
 (r90:(0<=-2+(-1)*x14+2*x18\/0<=1+x14+(-2)*x18))
 (r91:wj2 x19)
 (r92:wn7 x8 x11)
 (r93:wgM x12)
 (r94:bZV x9)
 (r95:znd x10)
 (r96:wgM x18)
 (r97:qro x27)
 (r98:wv9 x15)
 (r99:qVE x5)
 (r100:wgM x20)
 (r101:bZa x21)
 (r102:wqL x16)
 (r103:wsR x15)
 (r104:qro x5)
 (r105:bZa x8)
 (r106:qro x26)
 (r107:qa8 x10)
 (r108:zdd x8 x11)
 (r109:jpE x30)
 (r110:xau x2)
 (r111:wv9 x16)
 (r112:jXk x29)
 (r113:zHt x7)
 (r114:bZa x11)
 (r115:wqL x12)
 (r116:wqL x20)
 (r117:wgM x17)
 (r118:zNj x13)
 (r119:xAk x34)
 (r120:zqG x19)
 (r121:FBu x5)
 (r122:zqG x23)
 (r123:Feb x23 x38 x17)
 (r124:wn7 x13 x19)
 (r125:wgM x11)
 (r126:(0<=-6+(-1)*x12+x23\/0<=5+x12+(-1)*x23))
 (r127:wj2 x17)
 (r128:qT1 x13)
 (r129:xqn x1)
 (r130:zE4 x24)
 (r131:(0<=-8+(-1)*x12+x23\/0<=7+x12+(-1)*x23))
 (r132:xUz x13)
 (r133:xUz x35)
 (r134:zM8 x22)
 (r135:znd x12)
 (r136:jiH x13)
 (r137:qeH x36)
 (r138:(0<=-13+(-1)*x17+x36\/0<=12+x17+(-1)*x36))
 (r139:(0<=-79+(-1)*x3\/0<=78+x3))
 (r140:qVE x15)
 (r141:(0<=-10+x20\/0<=9+(-1)*x20))
 (r142:zqG x12)
 (r143:zqG x20)
 (r144:(0<=47+(-1)*x13\/0<=-48+x13))
 (r145:Ffx x7)
 (r146:zM3 x22)
 (r147:(0<=-12+x6+(-1)*x20+x22\/0<=11+(-1)*x6+x20+(-1)*x22))
 (r148:Vdh x13)
 (r149:(0<=152+(-1)*x27\/0<=-153+x27))
 (r150:FlQ x28)
 (r151:VIE x2)
 (r152:qa8 x20)
 (r153:(0<=55+(-1)*x13\/0<=-56+x13))
 (r154:(0<=54+(-1)*x1\/0<=-55+x1))
 (r155:FUG x23)
 (r156:zvJ x17)
 (r157:zM3 x16)
 (r158:(0<=-62+(-1)*x30\/0<=61+x30))
 (r159:VwS x13)
 (r160:(0<=188+(-1)*x29\/0<=-189+x29))
 (r161:(0<=-127+(-1)*x3\/0<=126+x3))
 (r162:xAk x24)
 (r163:VHJ x13)
 (r164:VHJ x35)
 (r165:(0<=98+(-1)*x34\/0<=-99+x34))
 (r166:(0<=132+(-1)*x26\/0<=-133+x26))
 (r167:qTt x36)
 (r168:(0<=-24+(-1)*x17+x36\/0<=23+x17+(-1)*x36))
 (r169:Vcv x13)
 (r170:(0<=68+(-1)*x1\/0<=-69+x1))
 (r171:(0<=-35+x1+x2+x7+x8+(-1)*x15+x21+(-1)*x23+(-1)*x33\/0<=34+(-1)*x1+(-1)*x2+(-1)*x7+(-1)*x8+x15+(-1)*x21+x23+x33))
 (r172:zL7 x12)
 (r173:(0<=73+(-1)*x13\/0<=-74+x13))
 (r174:(0<=72+(-1)*x1\/0<=-73+x1))
 (r175:(0<=-37+x1+x2+x7+x8+(-1)*x15+x21+(-1)*x23+(-1)*x33\/0<=36+(-1)*x1+(-1)*x2+(-1)*x7+(-1)*x8+x15+(-1)*x21+x23+x33))
 (r176:(0<=75+(-1)*x13\/0<=-76+x13))
 (r177:(0<=74+(-1)*x1\/0<=-75+x1))
 (r178:(0<=-38+x1+x2+x7+x8+(-1)*x15+x21+(-1)*x23+(-1)*x33\/0<=37+(-1)*x1+(-1)*x2+(-1)*x7+(-1)*x8+x15+(-1)*x21+x23+x33))
 (r179:zPc x20)
 (r180:VA9 x19 x22)
 (r181:xbo x10)
 (r182:zHt x16)
 (r183:zPc x15)
 (r184:zuQ x12)
 (r185:zL7 x16)
 (r186:wsR x17)
 (r187:zHt x12)
 (r188:(0<=124+(-1)*x5\/0<=-125+x5))
 (r189:Vyq x34)
 (r190:VFS x10)
 (r191:zM8 x20)
 (r192:(0<=133+(-1)*x28\/0<=-134+x28))
 (r193:(0<=-34+(-1)*x2\/0<=33+x2))
 (r194:qro x16)
 (r195:(0<=145+(-1)*x26\/0<=-146+x26))
 (r196:zL7 x20)
 (r197:(0<=74+(-1)*x10\/0<=-75+x10))
 (r198:(0<=78+(-1)*x10\/0<=-79+x10))
 (r199:(0<=78+(-1)*x1\/0<=-79+x1))
 (r200:jXk x23)
 (r201:Fah x23 x38 x17)
 (r202:(0<=-10+x17+x38\/0<=9+(-1)*x17+(-1)*x38))
 (r203:VNt x10)
 (r204:(0<=-84+(-1)*x30\/0<=83+x30))
 (r205:xip x22)
 (r206:FCX x10)
 (r207:(0<=258+(-1)*x27\/0<=-259+x27))
 (r208:(0<=-174+(-1)*x3\/0<=173+x3))
 (r209:jtG x24)
 (r210:(0<=-11+x17+x38\/0<=10+(-1)*x17+(-1)*x38))
 (r211:Vyq x10)
 (r212:Vyq x7)
 (r213:FBu x36)
 (r214:(0<=278+(-1)*x29\/0<=-279+x29))
 (r215:(0<=94+(-1)*x35\/0<=-95+x35))
 (r216:(0<=94+(-1)*x10\/0<=-95+x10))
 (r217:(0<=95+(-1)*x13\/0<=-96+x13))
 (r218:(0<=47+(-1)*x15\/0<=-48+x15))
 (r219:(0<=-24+x20\/0<=23+(-1)*x20))
 (r220:(0<=98+(-1)*x10\/0<=-99+x10))
 (r221:jK3 x19)
 (r222:zRl x20)
 (r223:FlQ x10)
 (r224:FlQ x1)
 (r225:Vdh x23)
 (r226:(0<=-13+x17+x38\/0<=12+(-1)*x17+(-1)*x38))
 (r227:xbj x20)
 (r228:(0<=110+(-1)*x10\/0<=-111+x10))
 (r229:(0<=110+(-1)*x7\/0<=-111+x7))
 (r230:(0<=54+(-1)*x22\/0<=-55+x22))
 (r231:(0<=225+(-1)*x26\/0<=-226+x26))
 (r232:(0<=-28+x6+(-1)*x20+x22\/0<=27+(-1)*x6+x20+(-1)*x22))
 (r233:(0<=114+(-1)*x10\/0<=-115+x10))
 (r234:(0<=-114+(-1)*x30\/0<=113+x30))
 (r235:(0<=-58+(-1)*x2\/0<=57+x2))
 (r236:xqn x20)
 (r237:(0<=118+(-1)*x10\/0<=-119+x10))
 (r238:(0<=354+(-1)*x27\/0<=-355+x27))
 (r239:(0<=59+(-1)*x24\/0<=-60+x24))
 (r240:(0<=-15+x17+x38\/0<=14+(-1)*x17+(-1)*x38))
 (r241:qTt x20)
 (r242:(0<=126+(-1)*x10\/0<=-127+x10))
 (r243:(0<=378+(-1)*x29\/0<=-379+x29))
 (r244:(0<=-254+(-1)*x3\/0<=253+x3))
 (r245:(0<=190+(-1)*x34\/0<=-191+x34))
 (r246:(0<=254+(-1)*x28\/0<=-255+x28))
 (r247:(0<=128+(-1)*x35\/0<=-129+x35))
 (r248:(0<=257+(-1)*x5\/0<=-258+x5))
 (r249:(0<=128+(-1)*x10\/0<=-129+x10))
 (r250:VFS x36)
 (r251:FXY x15)
 (r252:(0<=130+(-1)*x10\/0<=-131+x10))
 (r253:(0<=130+(-1)*x1\/0<=-131+x1))
 (r254:(0<=-66+x1+x2+x7+x8+(-1)*x15+x21+(-1)*x23+(-1)*x33\/0<=65+(-1)*x1+(-1)*x2+(-1)*x7+(-1)*x8+x15+(-1)*x21+x23+x33))
 (r255:xbo x20)
 (r256:(0<=134+(-1)*x10\/0<=-135+x10))
 (r257:(0<=-2+x0+x2+x8+x9+x10+(-1)*x11+(-1)*x23+(-1)*x33\/0<=1+(-1)*x0+(-1)*x2+(-1)*x8+(-1)*x9+(-1)*x10+x11+x23+x33))
 (r258:bZV x18)
 (r259:bZa x12)
 (r260:wgM x16)
 (r261:zh1 x20)
 (r262:zM8 x12)
 (r263:FUG x16)
 (r264:qVE x12)
 (r265:xbo x16)
 (r266:qoD x18)
 (r267:xip x19)
 (r268:xAk x16)
 (r269:zM3 x18)
 (r270:xrk x16)
 (r271:bZMh x12 x20 x23 x24 x38)
 (r272:bZV x16)
 (r273:bZa x18)
 (r274:wwj x16)
 (r275:(0<=x9+(-1)*x14+(-1)*x16+x18+(-1)*x33\/0<=-1+(-1)*x9+x14+x16+(-1)*x18+x33))
 : False := by
 have r:present (jYZ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39) utA:=⟨⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,r24⟩⟩⟩,⟨⟨⟨r25,r26⟩,⟨r27,r28⟩⟩,⟨⟨r29,r30⟩,⟨r31,⟨r32,r33⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r34,r35⟩,⟨r36,r37⟩⟩,⟨⟨r38,r39⟩,⟨r40,r41⟩⟩⟩,⟨⟨⟨r42,r43⟩,⟨r44,r45⟩⟩,⟨⟨r46,r47⟩,⟨r48,⟨r49,r50⟩⟩⟩⟩⟩,⟨⟨⟨⟨r51,r52⟩,⟨r53,r54⟩⟩,⟨⟨r55,r56⟩,⟨r57,⟨r58,r59⟩⟩⟩⟩,⟨⟨⟨r60,r61⟩,⟨r62,r63⟩⟩,⟨⟨r64,r65⟩,⟨r66,⟨r67,r68⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r69,r70⟩,⟨r71,r72⟩⟩,⟨⟨r73,r74⟩,⟨r75,r76⟩⟩⟩,⟨⟨⟨r77,r78⟩,⟨r79,r80⟩⟩,⟨⟨r81,r82⟩,⟨r83,⟨r84,r85⟩⟩⟩⟩⟩,⟨⟨⟨⟨r86,r87⟩,⟨r88,r89⟩⟩,⟨⟨r90,r91⟩,⟨r92,r93⟩⟩⟩,⟨⟨⟨r94,r95⟩,⟨r96,r97⟩⟩,⟨⟨r98,r99⟩,⟨r100,⟨r101,r102⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r103,r104⟩,⟨r105,r106⟩⟩,⟨⟨r107,r108⟩,⟨r109,r110⟩⟩⟩,⟨⟨⟨r111,r112⟩,⟨r113,r114⟩⟩,⟨⟨r115,r116⟩,⟨r117,⟨r118,r119⟩⟩⟩⟩⟩,⟨⟨⟨⟨r120,r121⟩,⟨r122,r123⟩⟩,⟨⟨r124,r125⟩,⟨r126,⟨r127,r128⟩⟩⟩⟩,⟨⟨⟨r129,r130⟩,⟨r131,r132⟩⟩,⟨⟨r133,r134⟩,⟨r135,⟨r136,r137⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨r138,r139⟩,⟨r140,r141⟩⟩,⟨⟨r142,r143⟩,⟨r144,r145⟩⟩⟩,⟨⟨⟨r146,r147⟩,⟨r148,r149⟩⟩,⟨⟨r150,r151⟩,⟨r152,⟨r153,r154⟩⟩⟩⟩⟩,⟨⟨⟨⟨r155,r156⟩,⟨r157,r158⟩⟩,⟨⟨r159,r160⟩,⟨r161,r162⟩⟩⟩,⟨⟨⟨r163,r164⟩,⟨r165,r166⟩⟩,⟨⟨r167,r168⟩,⟨r169,⟨r170,r171⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r172,r173⟩,⟨r174,r175⟩⟩,⟨⟨r176,r177⟩,⟨r178,r179⟩⟩⟩,⟨⟨⟨r180,r181⟩,⟨r182,r183⟩⟩,⟨⟨r184,r185⟩,⟨r186,⟨r187,r188⟩⟩⟩⟩⟩,⟨⟨⟨⟨r189,r190⟩,⟨r191,r192⟩⟩,⟨⟨r193,r194⟩,⟨r195,⟨r196,r197⟩⟩⟩⟩,⟨⟨⟨r198,r199⟩,⟨r200,r201⟩⟩,⟨⟨r202,r203⟩,⟨r204,⟨r205,r206⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r207,r208⟩,⟨r209,r210⟩⟩,⟨⟨r211,r212⟩,⟨r213,r214⟩⟩⟩,⟨⟨⟨r215,r216⟩,⟨r217,r218⟩⟩,⟨⟨r219,r220⟩,⟨r221,⟨r222,r223⟩⟩⟩⟩⟩,⟨⟨⟨⟨r224,r225⟩,⟨r226,r227⟩⟩,⟨⟨r228,r229⟩,⟨r230,r231⟩⟩⟩,⟨⟨⟨r232,r233⟩,⟨r234,r235⟩⟩,⟨⟨r236,r237⟩,⟨r238,⟨r239,r240⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r241,r242⟩,⟨r243,r244⟩⟩,⟨⟨r245,r246⟩,⟨r247,r248⟩⟩⟩,⟨⟨⟨r249,r250⟩,⟨r251,r252⟩⟩,⟨⟨r253,r254⟩,⟨r255,⟨r256,r257⟩⟩⟩⟩⟩,⟨⟨⟨⟨r258,r259⟩,⟨r260,r261⟩⟩,⟨⟨r262,r263⟩,⟨r264,⟨r265,r266⟩⟩⟩⟩,⟨⟨⟨r267,r268⟩,⟨r269,r270⟩⟩,⟨⟨r271,r272⟩,⟨r273,⟨r274,r275⟩⟩⟩⟩⟩⟩⟩⟩⟩
 exact (bk 60 uCq2 (bk 63 (bk 84 uCq9 (bk 62 uCrA (bk 78 uCrB (bk 61 uCrC (bk 51 uCrD (bk 4 uCrE (bk 13 uCrF (bk 14 (bk 85 uCrG (bk 86 uCq3 (bk 87 uCq4 (bk 88 uCq5 uCq6)))) uCq7)))))))) uCq8)) (load r)
private def bKD:=tree85 d (rL8 [JAm,JAn,JAo,JAp,JAq,JAr,JAs,JAt,JAu,JAv] JAm).get (rL8 [(uL),(uXG),(s 3 13 30),(uOu),(uZm),(uC0),(uC6),(s 3 9 30),((fun t=>jU (t%268435456) (t >>> 28))),(uRl),(uCk),(uIi),(uPB),(uCZ),(uNw),(uCz),(uAR),(s 4 11 27),(uHM),(uBq),(uAt),(uVF),(uEk),(uGn),(uVD),(uPs),(uKD),(uBc),(uMM),(uSq),(uDg),(uJA),(uTe),(uLh),(uAY),(uM6),(uak),(uGP),(uZh),(uZC),(uQK),(uB),(uAO),(uK),(uAZ),(uRH),(uIc),(uLB),(uJn),(uE7),(uC1),(uS9),(uaa),(uBl),(uBT),(uUw),(uSS),(uTN),(uCl),(uG6),(uV8),(uGF),(uA7),(uJm),(s 5 10 15),(uGZ),(uEm),(uQa),(uBx),(uJT),(uMq),(uGE),(uGN),(uAz),(uVc),(uVC),(uGz),(uMP),(uDe),(uJ2),(uPj),(uAk),(uFl),(uGy),(s 3 9 33),(uDd),(uOC),(s 3 9 28),(uBi)] (uL)).get (uL) 8 4 7
theorem uCnf {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39:ℤ}
 (r0:weu x28 x10)
 (r1:wdV x28 x10)
 (r2:0<=x29)
 (r3:wk6 x29 x28 x35)
 (r4:wdf x30 x10)
 (r5:wuj x30 x35 x28)
 (r6:wqZ x30 x10 x35 x28)
 (r7:0<=x31)
 (r8:wiO x31 x35 x10 x8)
 (r9:bZx x31 x35 x10 x8)
 (r10:weu x31 x21)
 (r11:wqA x23 x32)
 (r12:we7 x8 x11)
 (r13:web x8 x11)
 (r14:weQ x23 x38 x12)
 (r15:whw x23 x38 x12)
 (r16:we7 x5 x13)
 (r17:web x5 x13)
 (r18:we7 x4 x14)
 (r19:web x4 x14)
 (r20:we7 x7 x15)
 (r21:web x7 x15)
 (r22:wwy x2 x3 x16)
 (r23:qna x23 x38 x17)
 (r24:web x14 x18)
 (r25:web x13 x19)
 (r26:we7 x15 x20)
 (r27:web x15 x20)
 (r28:0<=x8)
 (r29:0<=1+x25)
 (r30:wnY x8 x25 x33 x37)
 (r31:wik x8 x25 x33 x37)
 (r32:weQ x35 x33 x23)
 (r33:wed x35 x33 x23)
 (r34:0<=x28)
 (r35:wdV x28 x35)
 (r36:wwq x10 x26)
 (r37:wyB x27 x29)
 (r38:0<=x37)
 (r39:wgY x37)
 (r40:0<=x39)
 (r41:who x33 x9 x0)
 (r42:wiS x33 x9 x0)
 (r43:wed x1 x9 x24)
 (r44:zkw x35 x28 x10 x8 x2)
 (r45:whw x30 x8 x2)
 (r46:whN x33 x23 x8 x2 x21 x1)
 (r47:0<=x23)
 (r48:wdH x37 x32)
 (r49:wdf x37 x32)
 (r50:0<=3+x3+x26)
 (r51:wh8 x23 x38)
 (r52:wnn x5 x26 x8 x2)
 (r53:wqo x5 x26 x8 x2)
 (r54:wlJ x6 x33 x23 x27 x8 x2)
 (r55:wmP x6 x33 x23 x27 x8 x2)
 (r56:wki x4 x33 x23 x3 x8 x2)
 (r57:wk9 x4 x33 x23 x3 x8 x2)
 (r58:wj1 x7 x33 x23 x38 x8 x2)
 (r59:zbh x7 x33 x23 x38 x8 x2)
 (r60:wfS x6 x4 x7)
 (r61:wdH x23 x24)
 (r62:wdH x37 x0)
 (r63:wdf x37 x0)
 (r64:zjT x27 x34 x33)
 (r65:wdH x38 x39)
 (r66:wdf x38 x39)
 (r67:jox x26 x34 x8 x9 x33 x11)
 (r68:wed x23 x38 x12)
 (r69:wdV x5 x13)
 (r70:wdV x4 x14)
 (r71:wdV x7 x15)
 (r72:zfY x2 x3 x16)
 (r73:zAf x17 x36)
 (r74:wpb x14 x18 x22)
 (r75:jOj x19 x22 x14 x20)
 (r76:0<=39+10*x26+(-7)*x27+(-1)*x34+2*x8+9*x9+(-7)*x33+4*x11+10*x38+5*x36)
 (r77:0<=13+3*x26+(-1)*x27+(-3)*x34+(-1)*x8+2*x9+6*x11+6*x38+3*x36)
 (r78:0<=52+13*x26+(-20)*x34+2*x8+12*x9+8*x11+16*x38+8*x36)
 (r79:0<=36+9*x26+(-6)*x27+(-2)*x34+5*x8+25*x9+(-14)*x33+4*x11+27*x38+3*x36+4*x22)
 (r80:0<=-6+(-1)*x26+x27+(-2)*x9+x33+(-2)*x11+(-2)*x38+(-1)*x36+(-1)*x22)
 (r81:bZa x12)
 (r82:bZV x11)
 (r83:wn7 x8 x11)
 (r84:wn7 x14 x18)
 (r85:bZV x18)
 (r86:bZa x0)
 (r87:wn7 x15 x20)
 (r88:bZa x19)
 (r89:wn7 x31 x21)
 (r90:bZV x14)
 (r91:bZa x21)
 (r92:wj2 x10)
 (r93:wj2 x13)
 (r94:wgM x15)
 (r95:bZa x20)
 (r96:wgM x12)
 (r97:wj2 x16)
 (r98:bZa x17)
 (r99:Fah x23 x38 x17)
 (r100:zdd x28 x10)
 (r101:bZa x4)
 (r102:xIu x2)
 (r103:zvJ x22)
 (r104:xAk x5)
 (r105:znd x23)
 (r106:bZa x11)
 (r107:(0<=52+(-1)*x27\/0<=-53+x27))
 (r108:xbo x26)
 (r109:zL7 x1)
 (r110:zuQ x24)
 (r111:(0<=56+(-1)*x29\/0<=-57+x29))
 (r112:bZa x6)
 (r113:zuQ x15)
 (r114:qTt x34)
 (r115:(0<=-42+(-1)*x3\/0<=41+x3))
 (r116:Xam x30)
 (r117:wsR x12)
 (r118:znd x16)
 (r119:qCy x35)
 (r120:zoZ x36)
 (r121:zoZ x19)
 (r122:wsR x20)
 (r123:wqL x17)
 (r124:znd x12)
 (r125:zL7 x15)
 (r126:VVJ x2)
 (r127:zuQ x12)
 (r128:qVE x15)
 (r129:qoD x24)
 (r130:(0<=-11+(-1)*x12+x23\/0<=10+x12+(-1)*x23))
 (r131:zNj x15)
 (r132:zM3 x23)
 (r133:(0<=-12+(-1)*x12+x23\/0<=11+x12+(-1)*x23))
 (r134:qCy x15)
 (r135:(0<=72+(-1)*x34\/0<=-73+x34))
 (r136:VAH x7)
 (r137:(0<=-25+x7+(-1)*x15\/0<=24+(-1)*x7+x15))
 (r138:zRl x36)
 (r139:qro x15)
 (r140:(0<=-26+(-1)*x2\/0<=25+x2))
 (r141:(0<=-13+x20\/0<=12+(-1)*x20))
 (r142:(0<=-28+(-1)*x2\/0<=27+x2))
 (r143:(0<=-5+x2+x8+(-1)*x16+x26+(-1)*x28+(-1)*x30+x31\/0<=4+(-1)*x2+(-1)*x8+x16+(-1)*x26+x28+x30+(-1)*x31))
 (r144:(0<=57+(-1)*x13\/0<=-58+x13))
 (r145:(0<=115+(-1)*x28\/0<=-116+x28))
 (r146:(0<=114+(-1)*x26\/0<=-115+x26))
 (r147:FXp x10)
 (r148:xqn x22)
 (r149:(0<=59+(-1)*x1\/0<=-60+x1))
 (r150:(0<=120+(-1)*x5\/0<=-121+x5))
 (r151:(0<=60+(-1)*x7\/0<=-61+x7))
 (r152:zhZ x12 x20)
 (r153:zdd x13 x19)
 (r154:zdd x14 x18)
 (r155:wgM x13)
 (r156:zqG x10)
 (r157:wsR x15)
 (r158:wj2 x20)
 (r159:wsR x16)
 (r160:wgM x17)
 (r161:zL7 x13)
 (r162:zRl x13)
 (r163:wgM x21)
 (r164:(0<=-53+(-1)*x3\/0<=52+x3))
 (r165:Vdh x5)
 (r166:zh1 x12)
 (r167:qro x13)
 (r168:xUz x13)
 (r169:zE4 x16)
 (r170:wgM x31)
 (r171:qoD x22)
 (r172:xip x13)
 (r173:(0<=45+(-1)*x13\/0<=-46+x13))
 (r174:(0<=99+(-1)*x5\/0<=-100+x5))
 (r175:(0<=106+(-1)*x26\/0<=-107+x26))
 (r176:zvJ x17)
 (r177:(0<=-120+(-1)*x3\/0<=119+x3))
 (r178:FXp x1)
 (r179:(0<=59+(-1)*x7\/0<=-60+x7))
 (r180:zM8 x12)
 (r181:qTt x19)
 (r182:Feb x23 x38 x17)
 (r183:(0<=-2+(-2)*x2+(-1)*x5+(-1)*x8+x13+(-1)*x15+x23\/0<=1+2*x2+x5+x8+(-1)*x13+x15+(-1)*x23))
 : False := by
 exact Gap74.uci (jYZ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39)
  (b 92 (b 46 (b 23 (efX jVpO FfR znY (l jV5M) VVa (l jV5N) (l (o (q FKj) jV5O)) zjZ (l (q jV5P)) (l (o zpw (q jV5Q))) (l (q (qu9~wlH))) (l (o xra zGM)) qUr qfG (l jV5R) (l (q (qnb~wgH~wgF))) FI3 VaZ Vxf (l (q (qUL~wiA))) VMS (l (q (zBD~whX))) (l jVpP)) (b 34 (b 28 (b 25 (b 24 (l jV5S) (l jVpQ)) (b 26 VA4 (b 27 (l jVpR) (l jVpS)))) (b 31 (b 29 woe (b 30 (l (q qoh)) (l jV5T))) jV5U)) (b 40 (b 37 (b 35 zoO (b 36 (l (q (jVz~zxy))) (l jVpg))) (b 38 (l jVph) (b 39 zD1 FB3))) (b 43 (b 41 qyN (b 42 (l (q jVpe)) (l (q jVpf)))) (b 44 xWk (b 45 (l (o jViq (q (qMI~jVz~jVA~jV8)))) (l (q jVpi)))))))) (b 69 (b 57 (b 51 (b 48 (b 47 (l jV5V) wv8) (b 49 (l (q (wfR~jV5))) (b 50 (l (q (whr~jV3))) (l jVpj)))) (b 54 (b 52 (l (o ziO xpK)) (b 53 jvu jaK)) (b 55 (l (q (jV5W~wmr))) jV5X))) (b 63 (b 60 jV5Y (b 61 zlT (b 62 xBN (l (q (wfR~jVj)))))) (b 66 (b 64 (l (q (a whr (v 0)))) (b 65 (l jV5Z) (l (q (wgH~wjc))))) (b 67 (l (q (wip~wgW))) (b 68 (l (q (a (a (a (a (a (a (k 50) jg1) (m (-20) wf0)) wf8) zy3) znR) wgh))) (l jV5a)))))) (b 80 (b 74 (b 71 (b 70 VGX XbA) (b 72 VPM (b 73 (l jVpU) (l (q (zid~wgG)))))) (b 77 (b 75 (l jVpV) (b 76 (l jVpW) (l (q (a (a (a (a (a (a (a (a (a (k 39) (m 10 jVV)) (m (-7) jVX)) whp) wf8) xTJ) VIY) zsX) (m 10 wgH)) (m 5 wgG)))))) (b 78 (l (q (a (a (a (a (a (a (a (a (k 13) xth) jVm) jt2) jVA) jV6) qfk) (m 6 wgH)) VwA))) (b 79 (l (q (a (a (a (a (a (a (a (k 52) (m 13 jVV)) (m (-20) wf0)) wf8) Fft) qKu) (m 16 wgH)) (m 8 wgG)))) (l (q (a (a (a (a (a (a (a (a (a (a (k 36) (m 9 jVV)) (m (-6) jVX)) zsQ) (m 5 (v 8))) (m 25 (v 9))) (m (-14) jV0)) zsX) (m 27 wgH)) VwA) zKW))))))) (b 86 (b 83 (b 81 (l (q (wtS~jVs~jVX~wgb~jV0~wf1~qdR~whF~jVb))) (b 82 zh9 zh3)) (b 84 xOP (b 85 (l (o (q (jVq~wkZ)) (q (qp4~wjS)))) qCf))) (b 89 (b 87 zMV (b 88 jVpX qGX)) (b 90 (l (o (q (jV1~wrk)) (q (xbF~wlH)))) (b 91 zl5 qRh))))))) (b 138 (b 115 (b 103 (b 97 (b 94 (b 93 xMs (l jXp)) (b 95 qhH (b 96 qSO qMF))) (b 100 (b 98 qTi (b 99 xll (l (o jV5f jV5g)))) (b 101 jVpY (b 102 (l jVi9) (l (o (q (wrF~jVH)) (q (a (k 7) (v 2))))))))) (b 109 (b 106 (b 104 jVhI (b 105 (l (o (q (a (k 31) jVE)) (q (a xzS (v 5))))) (l VIi))) (b 107 zHD (b 108 (l (o (q (a (k 52) jVm)) (q (a (k (-53)) jVX)))) (l (o (q (a (k 32) jVs)) (q (qz1~jVV))))))) (b 112 (b 110 (l (o (q (a (k 17) jVe)) (q (a qez (v 1))))) (b 111 (l (o (q (a (k 9) jVp)) (q (zr0~jVf)))) (l (o (q (a (k 56) jVw)) (q (a (k (-57)) jVd)))))) (b 113 (l jK7) (b 114 jVk5 (l (o (q (a (k 30) whp)) (q (qXY~wf0))))))))) (b 126 (b 120 (b 117 (b 116 (l (o (q (qVw~jVP)) (q (a (k 41) (v 3))))) (l (o (q (qo5~jVy)) (q (a (k 20) jVa))))) (b 118 (l Vda) (b 119 (l jVwa) (l (o (q (a (k 23) whJ)) (q (qk9~wgN))))))) (b 123 (b 121 (l (o (q (zFN~whF)) (q (zHA~wgG)))) (b 122 (l VKG) (l Xku))) (b 124 (l jVsr) (b 125 (l jTq) (l (o (q (a (k 17) jVo)) (q (qez~jVM)))))))) (b 132 (b 129 (b 127 (l (o (q (zQa~jVH)) (q (a zC5 (v 2))))) (b 128 (l jT6) jVhP)) (b 130 (l (o (q (a (k 20) jVp)) (q (qo5~jVf)))) (b 131 (l (o (q (zAX~jVN~jVU)) (q (zCe~jVI~jVR)))) jVhQ))) (b 135 (b 133 (l (o (q (zG4~jVR)) (q (zVA~jVU)))) (b 134 (l (o (q (zHA~jVN~jVU)) (q (zFN~jVI~jVR)))) (l jVp4))) (b 136 (l (o (q (a (k 72) whp)) (q (a (k (-73)) wf0)))) (b 137 (l jVqo) (l (o (q (a (a qej (v 7)) jVo)) (q (zF8~jVF~jVM)))))))))) (b 161 (b 149 (b 143 (b 140 (b 139 (l (o (q (zF8~whF)) (q (qej~wgG)))) (l jVp6)) (b 141 (l (o (q (qyU~jVH)) (q (a (k 25) (v 2))))) (b 142 (l (o jVpd jVpc)) (l (o (q (xQT~jVH)) (q (a (k 27) (v 2)))))))) (b 146 (b 144 (l (o (q (a (a (a (a (a (a VoB (v 8)) jVr) jVV) jVz) jVy) jVt)) (q (FT4~jVA~jVc~jVs~jVu~jVa~jV1)))) (b 145 (l (o (q (a (k 57) jVk)) (q (a (k (-58)) jVL)))) (l (o (q (a (k 115) jVz)) (q (a (k (-116)) jVu)))))) (b 147 (l (o (q (a (k 114) jVs)) (q (a (k (-115)) jVV)))) (b 148 (l (o (q (a (k 58) jVD)) (q (a (k (-59)) jVB)))) (l (o (q (a (k 28) jVb)) (q (xEm~jVO)))))))) (b 155 (b 152 (b 150 (l (o (q (a (k 59) jVe)) (q (a (k (-60)) (v 1))))) (b 151 (l (o (q (a (k 120) jVE)) (q (a (k (-121)) (v 5))))) (l (o (q (a (k 60) jVF)) (q (a (k (-61)) (v 7))))))) (b 153 (l (o (q (zCP~jVl)) (q (jVN~jVS)))) (b 154 (l (o (q (zWY~wj7)) (q (jVL~wj6)))) (l jV5F)))) (b 158 (b 156 qqa (b 157 (l (o (q (zCe~jVD)) (q (zAX~jVB)))) jVpZ)) (b 159 (l VTn) (b 160 (l VKh) xr7))))) (b 172 (b 166 (b 163 (b 162 (l jVq7) jVpN) (b 164 (l VJS) (b 165 (l (o (q (a (k (-53)) jVP)) (q (a (k 52) (v 3))))) (l (o (q (a (k 51) jVE)) (q (a (k (-52)) (v 5)))))))) (b 169 (b 167 (l jVhm) (b 168 (l jVwd) (l jV5e))) (b 170 jVhH (b 171 (l (o (q xLd) (q FRf))) (l jVp2))))) (b 178 (b 175 (b 173 (l (o (q (a (k 41) jVk)) (q (qVw~jVL)))) (b 174 (l (o (q (a (k 45) jVk)) (q (a (k (-46)) jVL)))) (l (o (q (a (k 99) jVE)) (q (a (k (-100)) (v 5))))))) (b 176 (l (o (q (a (k 106) jVs)) (q (a (k (-107)) jVV)))) (b 177 (l Fe0) (l (o (q (a (k (-120)) jVP)) (q (a (k 119) (v 3)))))))) (b 181 (b 179 (l (o (q (a (k 58) jVe)) (q (a (k (-59)) (v 1))))) (b 180 (l (o (q (a (k 59) jVF)) (q (a (k (-60)) (v 7))))) (l XdM))) (b 182 (l (o (q (a (k 30) jVi)) (q (qXY~jVh)))) (b 183 (l (o jV5c jV5d)) (l (o (q (xVE~jVE~jVA~jVL~jVo~jVU)) (q (a (a (a (a (a xDY (v 5)) (v 8)) jVk) jVM) jVR))))))))))))
  (d 11 (d 51 (uL 0x33cb) (d 60 (d 75 (bKD 0xa25201818a62c2a154701c0207040104114094c86d00c9c5685a131c8e2d0411cce01109a04a8b3439d0e22207f5e98370fcf427ccad0e3ccc23a5f4799d2e56e9333cd0fa22447f857251faba1e2086e7c2e375fc4d3e1f08fe3c83aab79369a75690bd428f40923cfa49f768d21d85e20dc4f1696366a6fd58a77a12443aa2362fc6888020889d8da29a7ae22221e04e6a05081b005e0020083c2f80bac67c20da027139466901ca43e0374069409d227089c6f80bac87c1b61c2a03e3f02d808600219d84f463b36e00104a82b233b816483b27772a0b700d0211004605042867613d20ecd6ce11008884442223102eabc3ff16e00a73e34a69e693c028b60fc9d483e1138d49fb60a4f114220a3a23a73e34a89e7feae2062901e28211) (d 81 JAm (d 82 JAn (d 6 (d 3 (jU 8555031 0x15e8f8be0924f14de8f043b07d1fa389e9f60d1e208e45a434924f14e28fac87) (jU 10752415 0x7be70710380a7f59f12eabd57014dc150eba9cd1429e6a674ae0d57111a6e9800582b07acff14dd4f707f7106c4dc9c1)) (d 3 (uRl 0x237922e1338163c81d21f604badb816674c09814809d014e95b708d59e18e3e683e17c240e790fa7023d22df9a2b2278cd1) (d 83 (d 86 (uCk 0x114fe67c5d9eb29d75e23324ea789ce4e6eaf3d8a49c70224f3d934f7934d9) (d 44 (jU 9634205 0x48466840c4be1af0b99de51f3db2e171763d93a693d742b229da28185c3709ded1f9d9a5fdd244551) (d 87 (uIi 0x4f4dccfaccf4ca75d788d6ea753d29e5375791630a44b16104cc9a7be4999) (d 88 (uPB 0x57e4fda41a0e1891e1ef87667fca773fc6ba3b3fe3fc9f92b082f8b91fb3904598b1c83904ff92be53bcfe691eb8b3) (d 89 (d 85 JAo (d 90 (jU 5247637 0x2e9ef1db8f59758b5e3d6dcabd59446852a44818bdf18f) (d 9 (d 91 (d 92 (uCZ 0x32c7d8e1c11c0ce63714a97c0c1a49149113c86d02f858890923239199dd126c39c0e090842a1) (d 84 (d 93 (uNw 0xf874ed8e1a638a27b3d638a4967e49c4f18a07c7cf4cd4824480) (d 94 (uCz 0x1d83e16da5b8934a4faefe4e4fc955a5f845f1a8d008f49e726fb) (d 95 JAp (d 96 (jU 7379484 0xcf19ecfd9f89489d0592734676229fc0981f612e0e1f889f9a4e8f21f2277e91) (d 97 (jU 5280284 0x5c8f71d939814175e91d114a7a95c1e8f8998f930f45f939) (d 98 (uAR 0x805482208e) (d 99 (d 100 (jU 4198941 0x1c77c5f22574dd74d7b9830d3863101119b1951c449778cef094f) (d 101 (d 102 (d 103 (s 4 11 27 0x680813cc46518ad00a3982f05330a34c298899f053668c4388113a2784388719909acd9013) (d 104 (uHM 0x1f033d9fefc6043b32d1e60772c78ba9ff1ee47010e409e177c190c4cb6e1e88b3dc43eee3) (d 105 (uBq 0x40c98319fd3e87363c28a718cf1ae9fe80a878d26629368790e847530e4937b6bb60f) (bKD 0x1a933693e93e5a63c24d4a92f3009498953111a64856634f9d3b3469960a025321f08ed66c369b8de703ead778fae7d04de27cf2c5d788be678e27c3d797095cc3f0c3c8da5870bbb89c8e61df27fcc499e7e99ffa11967d1e99f679ce5d6fa2853ca6dce5df14d8e9aa62295bc8a541a27d1767e3ceed40f1696f7420144294a32c95961694202112834b3ba9d8ee783c9e8f67c3e9f8f07cbd2c8480857f0e7c886021112f52c17008245241588efe8040a0900fe86a8b29c062bf068442840184984ca380c55e190e884490079a500753e29168d202ef4d80ea7c706e37d1d830ff9af9c5a3162f9f040bb07d38931d5033225f2e488e7c1f88c3d51e3c702df8942e9b0431c206147140c88f20914924d28954b25d3087f4ef0fcaf65f8a96c84f22213cbd10f7d257c4c05f69353e15e8af35401845f17ccc470804470929b1a15447fdbe5aa43e5e55db6a35c23208304fc3d30680953f3f07ebf5b87edc2f748aae9c78b5aef783e63ae3d9ba6e68570a47ea4a93c473e9710d373f83defdee759ce94ede3da4e55ce577bc1cce7f1f94e0f723d9f31ce3c3e4fb1e14f3f61212f987d3e9385be1fa9c7e415f6f81dbe6ff073380c475393583faf870762120870784ffcbe5b312d2744bc5eed71f4c1c6c81d57135d5d2c5e38d270f4b87234e4c358c513d1c3c64657233cecf5741804c785111e007861e216965288b20c8b520a125e028182347cfc0ffff14be483e3f41cfdf27d1f17c4f5bc61183c1e279082fb20e9073085e0d8b49707a3e8be473c7f64c13468c5d45fe1fe9384b7b87e80e3ffc2f74f71f703f07b10f32e7212301e2ec5ec4fc17481d501c933840721205ce3606651943887887dc477b11ffcbfca64c2d06c8c7c11e30278b04793fa39d89918d3c9f0203e607c9c26c395018cc9b034142f05e8860c346342208ef0f83cd6e92febb633a98068a2085bac082361e1388f008f314410762188d30144e050f846088182681b1009016a1e3be27fcf28da71fde3fe96721d6729cb317a5c7b7e33323c648f794acdea972f19a429a66f1bc7391b33b9a1e2ca0ef0bebe7aa590901097e2c2ba625d10c042225af4581701698fe1fd72ea878bf91e9fb6ca4c84327f0c8e1117e40230c514310c475c0a1d08c110304d02b4510090149ffe1fbf2ea878bf91e9fb6ca4c84327f0c8e1117e4022ac514310c47540a1d08c110304d02b4510090149fe3c1fa796aa1f2f2aedb51ae1190419c7a60d0129cf8040a49c88445ccd024f08848268680f1ee3c1f8f96aa1f2f2aedb51ae1190419c7a60d0129ce7c7ffd8fa04de27cf2d745ea382eb3c513e1ed3149731259a410791b3b21e0c3253e2208e3f03effa500e7a3e0424af971672e94201429016d44050171dff2d89aa879379736d47802a10204f8fe0d0119cf0146614a0cd2809c8e2a47b01900d9bf00998a410e8844d31713088240824e6e8090121af60faab127c1f8821e06149c7a1024060a2461e1308ef0781d73e63c5619c0704e3b8c0d19fe14dd20471d8f27484084504d7cc08145201188e785e07aa590901097e2c2ba625d10c042225af4581701618e7ca19ab70be7d3de47b7e6789518667a61097e38be7d26c11df95b93e7965cbdc5f9b72792e2578e3d18552af46d1a713c61e85e802098a2822188ea8e2088182681b100901116e3e747cfbefe04f27cf2cbaf72cb451bed3cae2ad34aea28f46ddd1e1b95e9c2c1a0329b10cb85e0329a0d93f28628740a3be0e445201788e7145f3d823bf2b727cf2cb97b8f6dc9e4b896e3d18552af46d1a713c61c94e5f)))) (uLB 0xe0a57f3c2553263c38f4f57d99b3812699a30fc79f63d06274444453e39bb40f)) (jU 5345821 0x5de7d77d04de4f9e5975e22f1f5ae8d7395c25732e3f8861e8dafe4f9))) (d 152 (jU 7478173 0x3be2772274624e5c53eeb851f1914f4815e47c75c2794073a02f25e67dba49bbcf0f443) (jU 7379739 0x67f9cfd9f89489d0592734676229fc0981f612e0e1f889f9a4e23c87c8997e91))))))))) (uJn 0x1faf7e2f9ebc9f9f2e5cbcf7f0fd75e8cfcb27f179abc022734e9f1fe4cfe39126c9d1))) (uB 0x5410089)) (d 152 (d 84 (d 101 (d 96 (bKD 0xb81fbfdccaa7c54da54a747c1180040a30c084475b3510dbd786c956b0d41124941d478c7a3c11d0a354ea3b5640af13e43565dc0573ea423c84dd16c3100e210951c1a3954f574321acc80c4354a8eb484244114ae2b20e035322608f321fe77dbed14c6e15410fdf488e87f922f824a8588655b16ccb922790511b1b0f847644d26c7fddf1fa298dc2a821fbe911d0ff245f04950b10cab62d997244f20a236341e88e7e27464f8420d85e1f8d0f84ec7cc2fe19f0f48cc39e30ca9c472e2be60c237302088f3fbe7eba2a02184f82381909c0be0d84f3a180b91c1018297c27d387c20e4462c2088e79e7ebd0c9d421a7c8e3249c5f13649e7a1c06e4b901c165f14fab8e0e4142c1f88f044348663234eb846089c8b1f2f056d817984c4ca4c382f646d65c84999721eb1e11) (d 97 (uS9 0x3cebc7bcf69482228e06731b85412ab019bc523503b7b416103f80c06677449bdf7) (d 98 (uAR 0x805482208e) (d 112 (d 156 (uak 0x1b33fe5c257f2fecbc06328f0732792f923e39c448e906313f63a13218343a14791e67f15cc2d1) (d 157 (jU 6361884 0xee37e73e77ac279cbf179f652fe0566dccf0bb0d1d47a3dc4688f383e43c) (d 91 (uaa 0x21fe71f9f5b2b4b1b127d77ab191279304435d1b17782396073801791794fbb45343df463) (d 158 (uBl 0x2006051b) (d 106 (d 159 (uBT 0x4030aa72c23896402118c8a4e) (d 103 (jU 4234008 0x17bb8478a9e24990a6ad04a5222407e15887e10cd80ad297) (d 102 (d 160 (uUw 0x1eefb7e392f2e53b48f9c0704139d07e) (d 117 (d 161 (jU 7476127 0x387f899788cfdf04fcf972607a7de4cd72466212461ff29e11a407c1122247846e0fd8b05c8a9) (jU 7480095 0x2f02f7878bf5d054496f8b0a9142a1272272b128c9cc00aa50d8142c32942304f820d94dc0dd583a1)) (d 118 (jU 5282461 0xb88dfe971cd23014157518845033c5703904c118ce83455c31) (d 122 (uSS 0x11b5f7c53f8902126968648b16212c446108536015cee3) (d 120 (bKD 0x3ca88c8a34f83f4fb7ff7f97647c94a48c9937a4ea4cdc893908fe449c48c99dc470dee4e20f8adb4f09f6449c8a2efd206d0f4e6fde7e98ab72f1ea44d28fe9381786c4a569c2561e4d42e87236ec1c44a684311e943812fefff9e7e54f3cfd934635c9fbc999f048032bb1e0c619d87c3f75e136ed384f6093224bae2c04bb7fffd9ef2527bfd2e622d288d8623f6228fc096481506a45a7f361a12ccffc104452e2588ed3f02fa6477c8eb9a9468b55d5142c80cf45714605249439d4464f875860a336382108ef89e5f77bfe2ef4239b9046e3137990c086a2b039948e27d44862a2c0c9b0ca91238acee2bb072227b9edeef7f83fc3de84f33498ccde64f531258396c24471da846624f1310181065f1991c527b15c0626b9e0d) (bKD 0xa31f2bb65c12eb9a9468b55d51e2c6834a1fd15c512752873a88c9f0ea458828cd8e88423d31ed507d3faa500824ac0bf4c46264701d13c0a110a10061261328e03157aa7d6d33e0af529c2f104b53a786271cd62353098813b8f07a426711be1c66282809ce08823b22b50c8f5b8bf84f1fc38b4137ebebe95317e979afa8048768f1afb991850820121b0a9f95944187d5ae45a3480bbd3603a9f5e8e5807e0a0e7fbe7cf4e3c5aa75c4996342255a3c5382251a102030711d8ee8c3b4dc85d0a5d4882380d85ec120934a2c4539dfc7c577dc66bafb41f4219bf46807a2490da3b0c2e0920a3262a1c08f64b35a2d53266d8cdb8b84b48fe79f8945a1448305096719412c514190060c611823f059b2aa01448c6c4111d5381f9afff9490f6d23ec0723e022036021236ae5a8051a3130c44720026a502ad1b0361770d1bf3dcc45cce0a0e00e04552030ab8d08847100432fd1f062ca2a0c47209290e8a07a0f47fe71e7ffda9df3fd713e7962e9ee59627c7cddca708bc3c90407a72364f975e2f8ddcbb41864a804f11dfdfdda65e3febc27e7cb9307a7de4cd72466212463fe53c23481f04488333c46e1fb161722a41c84c7c5311d75fcf25cbce9f986162c6588e0884041f6fe109152081f70385382b080a20dc8b294a72182581df8b7fbf6f231f784f9e51c5d5ee594789e1f2b957075a0f2771c084e0fe1361f370de2a91b41c64c7c5211c5abcf6475fe7e8e0d23fb995cc5c95c81783ddb9a5c96093d91783020293d726e61724b0c9515a1eed73122c7ad462c697e8b056242406c847111c7f377f57929dbc7fcba71e28f55d71628e80f15f8ab81d38ca4e1c06239f4623f4dc1bdc23641c66c7c5311f08b93efe8f2a866a01ef003cc8884078082a85a0144ac442f11c767d391df8fecad2c6c5d57ab15172213c4ac578b180b2445e3ced14ccfc3c84a0c1886c744a11ea9e3ce7c49c7877d958a549d94a609950714fd4c8522d62876b091de8932080353a2088ec8ab08d2efa7e3a3be189f1aaad570895c91640675cae1724ea2e388e4f9f0ea458828cd8d88c23d605f3f0f3ebfee89ede8e2e6a51a24f5dd5327947e4a8bb8a34c9e1184f75108b94366e0dd12a23644f7ff04b9fefdcf2a866a01ef003cc8884078082a85a0144ac442f11dd3ccbbba746fcfdab13b365c5d3d654ba2271565396605a4135e787d89a8ff8f42a03c1884a784d11fe0f787c6b3a18e98e8b8fcb784678ccf281ed10c1451cf44770c1446c6c3b11d7a3c65ed1fc4810a6ad062911203f0ac43f084602b3a5c1026c603511e7efa3fae54bfc17dd5495145409f3ba5193270833a8bb823200a7016362a6a846d75d004441c86c7c5111e310170a6c097dcfd5c74fbfaf23e584d96538bb799253c0b15b2dc22a0791618306232785cb85c5d1a41864c784c11c6b37efe5c7fae13e796483d3dcb2d1404fca708b4111304032711b0fd142f49741864c744811d2a98c882380a21e9c2f1aedf0ffea97227b7a3d8aa2993a27564a64f147e24a360a2a64f08c27a390da9b837424a3a2273dff1dde77d799a0ef44f3349abcd3d4c52c1cb612238ed423314f1310181061f9c526715c0624bce53)))))) (uJT 0x3c3e7ce5ea71fc0a56670254e5660b33a2e53f3)))) (jU 6429470 0x75bef9ddf95ed2c6c5d57ab1465c6c212d04ac578b123a5f3b45331b1f0f2122171)))))) (jU 4236055 0x5e7f3d152f38c90c275b946718249e1b81de185e7206be))))) (jU 4234010 0x5f2e54b9cd2313dba89c9d44f946e0ea708c5ee8358fe91)) (jU 3185563 0x2e17b0a624086b6831902788362430042ec9350fc81)) (jU 9640862 0x83e077d13131d3a263925107760ca07f8c40f360d139f8323f84a5291242a4a8491e3883f7c1f265191))))) (bKD 0x2e978be5504adcc0541aef4ef0b93ce98e69e481e0f988d8638238251a99e8788e96988288dce87623cc083feef8be89898e9d131c92883bb06503fc62079b0689cfc191fc2529489215254248f1c4477c99464424c6c785a11df9efbe2ff14e8c5397171f3ae147c645c905c23c8f8d71e2868b7dba49b715d0c1886e6c4811d07883ebe2f992463a744c724a20eec1940ff1881e6c1a273f0647f094a5224854bd0923c71477c994644549fdd6517de42bfaf27e7cb972f40c387ebaf4686514340179abc7949c78f8ff26e8cd49344e888cc3b0988d4e4258a30481c1b1580c17020102c22410880e16055ce271c4314e4290e2779e4f9a540753b1dcb47a5b87f33b31fd78c242529d1c5cfc1fe71e166e2e268ccb0332811d91cdcac7c23b51a0fd801886e704e11cf99d643ab05fd7145eb5572c50c224f04948cfb2c611c1046e583411df2007defccaf2e6c0b01e00e0409e88d4204e0014408542e11cbc2477dcde3d72eb8bad9d2ebd9e186d5ca561ece38617c722ec3c369bc462ff3b91d7a715eed6c2c5c1fab0b2bf8b87838d829269a1838180be59d91dd4cc4399fe17d169a3f2b32f1ad1ae1190419cba60ce802597c7f573e575718be6ea55d38f165c8b9a3bd317db93e1b9a05c61e1cf819264f11d88eec1f9cc4b95e6c752d95c0993efaf89fd11d6915b9608507a8215f14304608430410005c8e11d50c1046c743d11cfc2fe7f49d682bc1092ba8b8972e42e942014290165ea009c001868c583a11dd9f4c7ef91eaa29a3162d57246f0459011d73417241710503381870f11c88ed8e88c1466c7c4b11cd7c17e48fb95180c44749111c951dc467b8a9960a6339980cf542116279c62e7147caa8c4891ce36f34f4c51f2908a968fc8bc0408d680191c7275b919223993c348fc9347707e7461bcc9e727ebbfd949fc1d185b97f08d87c46d1b71f93487a6f5c3c1c448744511edd345c69c64e3fa0a70b83bc0e6af2bf358b4e0e298d63592a5a01eca72992634832552aaf6bf95996af498a11b96fb5c91d044d00b588ae0ab81a7cc481bb673c069b904267056847204082792c4369ccc81a422e4d158aeb0640851cdce8c4239773d5f3b7278f0fc231d4072455509da788a0bc1c79c87106409e9d0ba44ae418380d8b89023ba35)))))) (bKD 0xb72f17cc0986f13921f3da44f64527a6db4692e93d1cc5aaaa5528507926bec58e8beac148300dcd08a23f1eebe2740d14e9453911b133662074646c90442be8b30943f41417ec524ec3b8310dcd08e23b71bdf243e7b489ec8a4f4db68d25d27a398b5554aa50a0f24d7d8b1dbeac148300d0d88c239bec7ae880d0b84c8a33108ac4679040b4522b220869a3909390483330a24d7c0a047362288efc7e01565cd95324c1091a083334a44208247221388e0b))))))) (bKD 0x1440cb05c07ee19a2721b283c0403c08d41b13108a87b711f2f9b1a00a4828713c804423913930500fc6411c80502a839050a2a9a2cc34088394dcd89223a91587f83c1c8b706961e3ec6189eae19eb9abc65838961ede5cce8620c437301d88effc1ce369f991c1e3d938e3f1fd8d3051aec4f74e93e093df49f07ef11464a38e38fdbf09fea3c212637342b08e2820b))) (bKD 0x195458522d8f012062f18ecf174e06fae22b6a6a712bc479336ae787028c8c287ce077c4161712992830090e08e23b577e3f5f8cb8bd7e974bd4bcd3ea7e97897c704a7dfce68415512c86f63aa0804480ea78312c41a1186822152b0122e150a88ab1b2938586201884472382450c48a68e150421fd7e508834230a8140232988122e15214854f32938446480510022103928448a67a150922207f29e0182d1b99f5a9e19f5e23558bc4ea7a4bc5ac19b0ad5e798f3187040f9e1af8a99933221d6f84859080c30282844b4645028a24424087994848221555e0c4b168ee33d58cf2629eaf08cab0bc2729d4ac55606360acaf666618381013d9a27d161a188310d0f89c238ad08834230a8140232988122d810290a42a7904092106c88c96480c860e4a112299e84c2489553ca2c2584b17e2f4e2bddad858f9da3a98a3e3646222a28280c0bd2fcea5f9986b4f94f4cbf3497d2a88b8f28a121af11eb310474ca690d2a60fa10908aa2f8a70a9ca48efd01d0954bc3848592c3192d084a2220a7992e460e51e21))
  ⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,⟨r6,r7⟩⟩,⟨r8,⟨r9,r10⟩⟩⟩⟩,⟨⟨⟨r11,⟨r12,r13⟩⟩,⟨r14,⟨r15,r16⟩⟩⟩,⟨⟨r17,⟨r18,r19⟩⟩,⟨r20,⟨r21,r22⟩⟩⟩⟩⟩,⟨⟨⟨⟨r23,r24⟩,⟨r25,⟨r26,r27⟩⟩⟩,⟨⟨r28,⟨r29,r30⟩⟩,⟨r31,⟨r32,r33⟩⟩⟩⟩,⟨⟨⟨r34,⟨r35,r36⟩⟩,⟨r37,⟨r38,r39⟩⟩⟩,⟨⟨r40,⟨r41,r42⟩⟩,⟨r43,⟨r44,r45⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r46,r47⟩,⟨r48,⟨r49,r50⟩⟩⟩,⟨⟨r51,⟨r52,r53⟩⟩,⟨r54,⟨r55,r56⟩⟩⟩⟩,⟨⟨⟨r57,⟨r58,r59⟩⟩,⟨r60,⟨r61,r62⟩⟩⟩,⟨⟨r63,⟨r64,r65⟩⟩,⟨r66,⟨r67,r68⟩⟩⟩⟩⟩,⟨⟨⟨⟨r69,r70⟩,⟨r71,⟨r72,r73⟩⟩⟩,⟨⟨r74,⟨r75,r76⟩⟩,⟨r77,⟨r78,r79⟩⟩⟩⟩,⟨⟨⟨r80,⟨r81,r82⟩⟩,⟨r83,⟨r84,r85⟩⟩⟩,⟨⟨r86,⟨r87,r88⟩⟩,⟨r89,⟨r90,r91⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r92,r93⟩,⟨r94,⟨r95,r96⟩⟩⟩,⟨⟨r97,⟨r98,r99⟩⟩,⟨r100,⟨r101,r102⟩⟩⟩⟩,⟨⟨⟨r103,⟨r104,r105⟩⟩,⟨r106,⟨r107,r108⟩⟩⟩,⟨⟨r109,⟨r110,r111⟩⟩,⟨r112,⟨r113,r114⟩⟩⟩⟩⟩,⟨⟨⟨⟨r115,r116⟩,⟨r117,⟨r118,r119⟩⟩⟩,⟨⟨r120,⟨r121,r122⟩⟩,⟨r123,⟨r124,r125⟩⟩⟩⟩,⟨⟨⟨r126,⟨r127,r128⟩⟩,⟨r129,⟨r130,r131⟩⟩⟩,⟨⟨r132,⟨r133,r134⟩⟩,⟨r135,⟨r136,r137⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r138,r139⟩,⟨r140,⟨r141,r142⟩⟩⟩,⟨⟨r143,⟨r144,r145⟩⟩,⟨r146,⟨r147,r148⟩⟩⟩⟩,⟨⟨⟨r149,⟨r150,r151⟩⟩,⟨r152,⟨r153,r154⟩⟩⟩,⟨⟨r155,⟨r156,r157⟩⟩,⟨r158,⟨r159,r160⟩⟩⟩⟩⟩,⟨⟨⟨⟨r161,r162⟩,⟨r163,⟨r164,r165⟩⟩⟩,⟨⟨r166,⟨r167,r168⟩⟩,⟨r169,⟨r170,r171⟩⟩⟩⟩,⟨⟨⟨r172,⟨r173,r174⟩⟩,⟨r175,⟨r176,r177⟩⟩⟩,⟨⟨r178,⟨r179,r180⟩⟩,⟨r181,⟨r182,r183⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKE:=tree85 d (fun i=>[JAw,JAx,JAy,JAz,JA0,JA1,JA2].getD i JAw) (rL8 [(uTp),(uDW),(uQc),(uCQ),(uQd),((fun t=>jU (t%268435456) (t >>> 28))),(uIf),(uNt),(uHi),(uFo),(uC6),(uM0),(s 4 13 27),(uFg),(uIt),(uLC),(uFG),(uAR),(uAz),(uXB),(ubA),(uCD),(uUC),(uMy),(uan),(uA5),(uDL),(uM4),(uFb),(uDD),(uOk),(uFl),(uBr),(uJd),(uER),(uSW),(uOF),(uJ2),(uA4),(uDd),(uLe),(uI),(uHI),(uET),(uV1),(uEe),(uRi),(uAC),(uXX),(uPU),(uNP),(uHr),(uDw),(s 4 10 27),(uFt),(uXx),(uB5),(uG6),(uOQ),(uA7),(uA0),(uLj),(uCN),(uBB),(uAT),(uYZ),(uYw),(uG3),(uao),(uV4),(uF0),(uEQ),(uMs),(uIb),(uU9),(uJs),(uEt),(uVK),(uDU),(uOz),(uB),(uLh),(uHz),(uBn),(uHe),(uB1),(uDC),(uBC),(uAg),(uGh),(uAh),(uBE),(uXv),(uUw),(uEI),(uKc),(uRE),(uDZ),(uX8)] (uTp)).get (uTp) 8 3 7
theorem uCng {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41:ℤ}
 (r0:weQ x8 x29 x10)
 (r1:whw x8 x29 x10)
 (r2:weu x29 x11)
 (r3:wdV x29 x11)
 (r4:0<=x30)
 (r5:wiO x30 x37 x11 x8)
 (r6:bZx x30 x37 x11 x8)
 (r7:weu x30 x22)
 (r8:wdV x30 x22)
 (r9:wzr x31 x29)
 (r10:ze5 x31 x29 x8 x26)
 (r11:wyq x31 x29 x8 x26)
 (r12:zkP x32 x8)
 (r13:wdH x32 x31)
 (r14:wye x32 x8 x31)
 (r15:wqA x24 x33)
 (r16:we7 x8 x12)
 (r17:web x8 x12)
 (r18:weQ x24 x40 x13)
 (r19:we7 x5 x14)
 (r20:we7 x4 x15)
 (r21:we7 x7 x16)
 (r22:web x7 x16)
 (r23:wwy x2 x3 x17)
 (r24:wwy x24 x40 x18)
 (r25:qna x24 x40 x18)
 (r26:web x15 x19)
 (r27:we7 x14 x20)
 (r28:web x14 x20)
 (r29:we7 x16 x21)
 (r30:web x16 x21)
 (r31:0<=x8)
 (r32:0<=1+x26)
 (r33:wnY x8 x26 x34 x39)
 (r34:wik x8 x26 x34 x39)
 (r35:weQ x37 x34 x24)
 (r36:wed x37 x34 x24)
 (r37:0<=x29)
 (r38:wdV x29 x37)
 (r39:wwq x11 x27)
 (r40:0<=x39)
 (r41:wgY x39)
 (r42:0<=x41)
 (r43:who x34 x9 x0)
 (r44:wiS x34 x9 x0)
 (r45:weQ x1 x9 x25)
 (r46:wed x1 x9 x25)
 (r47:zkw x37 x29 x11 x8 x2)
 (r48:whN x34 x24 x8 x2 x22 x1)
 (r49:wdf x35 x32)
 (r50:wiF x35 x3)
 (r51:0<=x24)
 (r52:wdH x39 x33)
 (r53:wdf x39 x33)
 (r54:0<=x36)
 (r55:xek x29 x27)
 (r56:0<=3+x3+x27)
 (r57:wh8 x24 x40)
 (r58:wnn x5 x27 x8 x2)
 (r59:wqo x5 x27 x8 x2)
 (r60:wlJ x6 x34 x24 x28 x8 x2)
 (r61:wmP x6 x34 x24 x28 x8 x2)
 (r62:wki x4 x34 x24 x3 x8 x2)
 (r63:wk9 x4 x34 x24 x3 x8 x2)
 (r64:wj1 x7 x34 x24 x40 x8 x2)
 (r65:zbh x7 x34 x24 x40 x8 x2)
 (r66:wjW x6 x5)
 (r67:wh8 x5 x6)
 (r68:wfS x4 x7 x6)
 (r69:wfS x6 x4 x7)
 (r70:wdH x24 x25)
 (r71:wdf x24 x25)
 (r72:wdH x39 x0)
 (r73:wdf x39 x0)
 (r74:zjT x28 x36 x34)
 (r75:zRG x36 x28 x34)
 (r76:wdH x40 x41)
 (r77:wdf x40 x41)
 (r78:jay x27 x36 x8 x9 x34 x12)
 (r79:wed x24 x40 x13)
 (r80:wdV x5 x14)
 (r81:wdV x4 x15)
 (r82:wdV x7 x16)
 (r83:zfY x2 x3 x17)
 (r84:zAf x18 x38)
 (r85:wpb x15 x19 x23)
 (r86:jOj x20 x23 x15 x21)
 (r87:0<=33+10*x27+(-7)*x28+(-1)*x36+2*x8+9*x9+(-7)*x34+4*x12+10*x40+5*x38)
 (r88:0<=12+3*x27+(-1)*x28+(-3)*x36+(-1)*x8+2*x9+6*x12+6*x40+3*x38)
 (r89:0<=44+13*x27+(-20)*x36+2*x8+12*x9+8*x12+16*x40+8*x38)
 (r90:0<=27+9*x27+(-6)*x28+(-2)*x36+5*x8+25*x9+(-14)*x34+4*x12+27*x40+3*x38+4*x23)
 (r91:0<=66+23*x27+(-17)*x28+14*x8+90*x9+(-51)*x34+14*x12+161*x40+10*x38)
 (r92:0<=-5+(-1)*x27+x28+(-2)*x9+x34+(-2)*x12+(-2)*x40+(-1)*x38+(-1)*x23)
 (r93:bZV x12)
 (r94:bZV x18)
 (r95:bZV x13)
 (r96:wwj x18)
 (r97:bZa x10)
 (r98:bZa x16)
 (r99:bZa x17)
 (r100:zmD x19)
 (r101:bZV x21)
 (r102:wwj x16)
 (r103:zMg x20)
 (r104:wgM x17)
 (r105:qwK x19)
 (r106:wwj x21)
 (r107:wn7 x16 x21)
 (r108:qSY x20)
 (r109:(0<=10+(-1)*x2+x3+2*x9+x12+(-1)*x15+2*x17+2*x18+x19+2*x24+3*x27+x34+(-4)*x36+(-1)*x37+x40\/0<=-11+x2+(-1)*x3+(-2)*x9+(-1)*x12+x15+(-2)*x17+(-2)*x18+(-1)*x19+(-2)*x24+(-3)*x27+(-1)*x34+4*x36+x37+(-1)*x40))
 (r110:bZV x19)
 (r111:wj2 x14)
 (r112:zdd x15 x19)
 (r113:Fah x24 x40 x18)
 (r114:bZa x0)
 (r115:wj2 x16)
 (r116:wj2 x17)
 (r117:wgM x21)
 (r118:wv9 x20)
 (r119:bZa x18)
 (r120:wj2 x13)
 (r121:bZa x22)
 (r122:zoZ x11)
 (r123:jpE x10)
 (r124:bZa x12)
 (r125:zoZ x37)
 (r126:zoZ x14)
 (r127:Feb x24 x40 x18)
 (r128:bZV x34)
 (r129:xau x2)
 (r130:wqL x13)
 (r131:zRl x5)
 (r132:qa8 x11)
 (r133:wv9 x17)
 (r134:(0<=-16+(-1)*x10\/0<=15+x10))
 (r135:wgM x18)
 (r136:VPP x5)
 (r137:(0<=-38+(-1)*x3\/0<=37+x3))
 (r138:zPc x1)
 (r139:znd x23)
 (r140:zh1 x17)
 (r141:zNj x7)
 (r142:zqG x20)
 (r143:FBu x5)
 (r144:jtG x27)
 (r145:Vcv x28)
 (r146:zoZ x24)
 (r147:wsR x21)
 (r148:zdd x29 x11)
 (r149:xbj x11)
 (r150:zHt x25)
 (r151:bZMh x13 x21 x24 x25 x40)
 : False := by
 exact Gap74.uci (jYb x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41)
  (efBc (l (q (a (a (v 8) jVw) wfP))) (l (q (zLE~jVd~wgg))) (l (q (qzK~wf1))) (l (q (jVw~wgh))) zpo (l (q (a (jVa~whr~jVG) (v 8)))) (l (o zNd (q (jVy~wfR~jVJ~jVA)))) (l (q (qon~wlj))) (l (q (jVy~woi))) (l (q (VQD~qVq))) (l (q (FRf~zdo~jVA~jVV))) (l (o (q (jTM~qAV)) (q (a (a (a (a (k 2) jV1) wuL) (v 8)) jVs)))) (l (q (Vvg~jVA))) (l (q (jV3~jV1))) (l (o (q (a (a (k 3) jV5) (v 8))) (q (jV5~jVt)))) (l (o jz0 zuZ)) xIk xrT (l (q (jVf~wkY~wir))) (l (q (a (v 5) wiI))) (l (q (a (v 4) wiq))) (l (q (a (v 7) wjk))) (l (q (zBD~wiR))) (l jVhe) (l (q (jVf~wkY~zMR))) (l (q (Vf9~wh6~zEo))) Vay (l (q Xmw)) VM2 (l (q (jVc~wlH))) (l jVpk) woe (l (q qa0)) (l (q (a (a (a (v 8) jVV) zsQ) wjc))) (l (q (jVA~jVs~zsr~wgW))) (l (q (wfR~whp~woK))) (l (q (jRB~wpd))) znY (l (q (jVw~zhT))) (l (q (xEa~jVX))) qyN (l (q jRW)) xti (l (q (wf0~wgb~jVj))) (l (q (a (whp~jV6) (v 0)))) (l (q (qvP~wzA))) (l (q (qgP~zco))) (l (o (q (wfR~jVw~jVJ)) (q (jV2~wfR~jVw~jVA~jV8)))) (l (q (a (a (a (a (whp~jVp) (v 8)) (v 2)) jVO) (v 1)))) (l (q jUt)) (l (q (qTB~wmg))) wyf (l (q (wgW~jV4))) (l (q (wjc~jV0))) zP0 (l (o zsT jVi2)) (l (q (qHn~jVX))) (l (o zgh xfs)) (l (q (wlU~jVm~wf8~wmr))) (l (q (wkw~jVX~wgA~wtK))) (l (q (wkI~whp~woK~jVu~wf8~wmr))) (l (q (wkC~wf0~wpd~jVz~wgA~wtK))) (l (q (a (a (a (a (a (v 4) whp) woK) jVP) (v 8)) jV7))) (l (q (a (a (a (jVY~wf0~wpd) (v 3)) jVA) jV8))) (l (q (a (a (a (a (a (v 7) whp) jVp) wkY) (v 8)) (v 2)))) (l (q (jVF~wf0~jVf~wh6~jVA~jVH))) zq7 zxJ zu9 zlT (l (q (jVf~jV9))) (l (q (jVp~jVv))) (l (q (wgW~jVj))) (l (q (a wjc (v 0)))) (l (q (jVz~zy6~whp))) (l (o qyr (q (jVu~qeE~wf0)))) (l (q (wh6~wnS))) (l (q (wkY~wia))) (l (q (a (a (a (a (a (a (k 48) (m 15 jVX)) VIh) wf8) zy3) zsr) wgF))) (l (q (jVp~wh6~whA))) (l (q (jVE~wiA))) (l (q (jVY~whX))) (l (q (jVF~wiR))) (l jVhk) (l (q (zMR~wgH))) (l (q (FHc~jVU))) (l (o (q (wlS~jVU~jVM)) (q (wlH~jVU~jVM)))) (l (q (a (a (a (a (a (a (a (a (a (k 33) (m 10 jVX)) (m (-7) jVu)) whF) wf8) xTJ) (m (-7) wf0)) zyX) (m 10 wh6)) (m 5 wgH)))) (l (q (a (a (a (a (a (a (zG9~xNE~jVz) (m (-3) wgG)) jVA) jV6) xTo) (m 6 wh6)) jLU))) (l (q (a (a (a (a (a (a (a (k 44) (m 13 jVX)) VIh) wf8) Fft) zUO) (m 16 wh6)) (m 8 wgH)))) (l (q (a (a (a (a (a (a (a (a (a (a (k 27) (m 9 jVX)) VXA) qeE) (m 5 (v 8))) (m 25 (v 9))) (m (-14) wf0)) zyX) (m 27 wh6)) jLU) qfs))) (l (q (a (a (a (a (a (a (a (a (k 66) (m 23 jVX)) (m (-17) jVu)) (m 14 (v 8))) (m 90 (v 9))) (m (-51) wf0)) (m 14 jVI)) (m 161 wh6)) (m 10 wgH)))) (l (q (wpB~jVm~jVu~wgb~wf0~wgT~qQx~wip~jVR))) zre qCf zh8 (l (o (q (wh9~jVn)) (q qhD))) zRY zC6 xll (l VVT) xr4 (l XfZ) (l (o (q (wmT~jVl)) (q (a (k 3) jVS)))) xr7 (l jV3y) (l jV5G) (l (o (q (jVr~wrk)) (q (qkQ~wlH)))) (l (o (q (wtS~jVl)) (q (a (k 5) jVS)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (zCe~jVH) (v 3)) jV6) jVI) jVo) wkN) wkZ) jVh) wpd) xNE) wf0) jhx) whr) wh6)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a zAX (v 2)) jVP) wgb) jVN) jVM) wjq) wjS) jVi) woK) qZO) whp) (m 4 wgG)) wfR) wkY)))) qHc xQ8 (l (o (q (qdh~wj7)) (q FHc))) (l (o (q (qvY~wh6~zEo)) (q (FcB~wkY~zMR)))) zMV qTi (l jZ4) (l VJS) (l jVrs) qTd (l jXp) xGA (l (o (q (zFN~jVJ)) (q (zHA~jVG)))) (l Vjv) zh9 (l (o (q (zFN~whr)) (q (zHA~wfR)))) jVhv (l (o (q (VQY~wh6~zEo)) (q (wh7~jVf~wkY~zMR)))) (l (o (q xVX) (q wf0))) (l jVhl) (l VN9) (l jVqk) (l jV4b) (l jVho) (l (o (q (zS0~jVD)) (q (zzw~jVB)))) xzV (l (o (q (a (k 36) jVE)) (q (a (k (-37)) (v 5))))) (l (o (q (xFX~jVP)) (q (a (k 37) (v 3))))) (l (o (q (zC5~jVe)) (q (a zQa (v 1))))) (l VIi) (l VK6) (l jV5H) (l (o jVpb jVpa)) (l jV5b) (l (o (q (a (k 43) jVm)) (q (jcB~jVX)))) (l (o (q (a (k 69) jVz)) (q (a (k (-70)) jVu)))) (l (o (q (zFN~jVp)) (q (zHA~jVf)))) jVhM (l (o (q (xMT~wgh)) (q (jVd~wf1)))) (l (o (q (a (k 26) jVJ)) (q (qvQ~jVG)))) (l (o (q (a (k 13) jV9)) (q (zY3~jVv)))) (l (o (q (zM5~jVx~jVp~jVv~wh6)) (q (jVk~jVW~jVf~jV9~wkY)))))
  (d 66 (bKE 0x221748a0f31858f5fb46690f271a275387905562124a99b10925751496743c8c1538c1182f1a274d8973623cfc2904864550bd0cc21f34f174327fd7bc65961d6ce2fdbc5e4bfaf4b938b636cd2c99f3787c2f7bc6198b7b3e4124bf5e08af112046647d2642e49e3e0ea79e2ce01639e47240a777520257217259915b6944788a5b9d5f68f2aab05a2ed45e46d8649b65d9e9e82f3b6ec85657b09f34f17419feaf78c5961d6cebe57abe97a2e4e2d8db34593f89e1785ef78c198b7bf804629e2d5e58f076c19b23d08d82769e3c429672a679c2e9291ce5f0a4798c098523649b36478844f878e52422964b20492ebe40244218920288f602b10cb93e8d90f0084ac3a0aa1c9e9a62ab21a4203a870a406149eab1aaae4812092bc3ce869aafe10024362905e7c47af09f001ca7a73348e9d4e54ca54d25109e51e499c204044ba7cf343395e71e218dec26a371bab506ed06c6e4e55a5c150b1a27e573484225b63ba5aeed00601a170f42f6236bbb377c77d61c63e303d8f5d8fee068f4adfe8ea8a4d8a445dafe499bfe7fba781d73a979fefc4c17df6783c41e4e7051d3c083051b1c1079f8e2479266782246a62243ec54e0384163c7123d471c5fc4e21d8cc81f0ff4f93ecb8ef103ddc989a793637a1e13549294a255d23ea3abcf47413d3f1007f653f9f1f3e2fb2e3bc44f0ae4c79c5c9b1bd454d0f45094a255d47d77f0f2ee9bc784f5f88c3bb31394eeb85e6d89a832261c82ac482f2294747826c3a1805b471d1ff2666c26c1947fc1c068684b0bd9c4f93e9ec7c6fb709f001ca7a729f37a753953269f24fe51e4988481c25ff32795e22d2230ded0691393dfae576d9360d131c854f122b4e2a8d71f1343c30167a38d1fe4d4b1389c0d47f838090d89817b5140050473025838809d90648a00eb03998a012c00338c0a7148c05031190dd13909ce5001406768503080a73c5819dacda4ecef72f7507251b94250263d7b060f6265a1293933089926a5945db967d3a7bc5c4a1e65bf12c5f1f5f3c20f107941c1474f020c146c7041e7e3891e4999e0891a98890fb1538061058f1c48f3fc5bc711484f6c4f13c9f8dc385f4c139ea49d124f17a70754932790788fd47a4c4406047fc93d5e24c88a2bb6847ce3c8f5cc878422318d2384447024f7d52d71388d09848133d2e34b7d1df2361d72388d4bfc200486c540bcfaf9e107883ca0e0a3bb832051b6c1079f8e251b1e0891a98890fb153806105b71248f24d316f1c45013c7c1f8f07a5904324364b6c12111d94800c13fc547455f8c2f11c7c3cc1e3f26d08c68f6d593ce13e9cda4d108173a8d2af4a4310ff1e92e316c43150ce719553424894947b69544010094fc418efc7195fc20c6854400bce4928514ba0f2197831dcc9066a969015c408553980a50f25765408925794d041dd291d29a517e230637a68e168252a2705e2fb47955582d176a2f236c728db69d965e82f3f7e1486f16843cba5e163c3b619b479323613b9c790ab3aa63f38ba949ce8f230a9cc1305c8da4cdb6279f851c90b09617a18bf7a3d2baada66ae2e16ae8a6c22a8e65d0102242425fa2e9eafc3509cfa59ea2eb4eb1856940f468f2600214e59a7d783c2907c2865e17ea3a3273174e20d1e8e239148f20d855b48cdc4c41c9cd1ecc5f86c0bd1ec5007c4257ad11e11e08f11f44dcd3ad08e90915cdcbc416efb49ff790787c07ae8e4bc6670d589353a4cae866673a278f2a6730e5732d454470670d59cf473ccf2e5763fe5abf11c0749425d) (d 93 JAw (d 94 (bKE 0x17c80488431240511e728f5545730214f433083c8a4182632265443142412242176166462221256a6e200a93f0e05a930d0b29860919009e8500405218c884d72a804869402c51f130d0b29860919009e85004052188884972a804869802c51e930d0b29860919009e85004052194884972a8075402a4fca1e6d300189d9c9f04f94bc2be95357ca673a22e4b18fd91e8918ceaf0491688f947c96d201c73d87a493e259f91e0932084862e25e1c370593f797c9f93fbc9e7a7c797fa39a7693820213f97395fd1364f5e6ae5a08a2587ee4434de4fe793f127ebbe43b3ef8c9cd27c16ce9e29318ff71f2498a3cd83c97c526424012023f947f2935198ab7cf60fa932dd8a4c04842438f847d82d26884790bf6f7f30dbc6de89f44993e4db6db890dd17071f663ad87135ec6c0c8b88c7963cb87edbcf5eeec470970fcc7063c6445e4bf6fe7dbf1b7e5821df21d9f7c76e6dbe13678f1b98a7fb4f936c49e6273b990d806c13f19f8dccfdb7e7b97d6d96a86e603664f827d82d2687c720bc18774bc73707281c888cf728869d8a2729c8b204a7f03b7e2227f2124861ca4e367bded860a06882fbc814cb0108793c8a0005cf2c2f022487f86c1b23e8a2779d23c948026e5b64ddd4de637018b9b626020a39e401f02cbc0c90e1174430038ac0b17ce17d9f37daf4be2f2fd3725d2f380f69dbd4008fe9d0643b415f9ebda0f4042f88687de4717b3cded74bc5cbe9b25a5c860767b7d00008fd34121bb7cf5d861f00202f8300d0e09017fd9e0f107939c147770640a36d820f3f1c4a363c1123531121f62a701c20b6e2491e4990e38bf89a438f673f27e9cc2fb65f0bf0ca7d3f9faf9b238f3ff25f0c0c4fe5e222269c9f1cba8fc19d890838702c7afa89fc830bed97c2fc337f3f5f36471e7f0660c0c4fe5f048718d93c4fa72e63806464ea2259fe0cfb39fe4fc2fdb2fc2fe1cdfe6b24f95a4c7e61f3f593c10081399cd65d533a727c4fd3cfd608440f4c3647068f168f77d9cff19e17ed97e17f0e6ff35927cad263f30f9fac9e080409cce6b2f199d393e27e9e5db35821103d3099b160efef2a5ba6f4e9611e61dc599b3127dc34f1021372d2249a7d1dde80ee11d0728a181082f18ee1ecf279ec49b1a676a9cbe2f85f2fc2efadc6a69a0942912dce5dec53adde8f10ce72879852c9906780083914b82f485005082842805070b0f4c96416216b9101830bc9601f9bec06d491f3923c923d817c8b5e36cc3662d749233d2470dc2e952a654f854fd241a9d54e0bd12424a9634a95f491e7afed79211582a54bf86a890d0e217a28787d2c8287e4b14b248447652003053d47455f8c2835fecf07883c9ce0a3c51828d0e283cfc7121c5b06ccf0448d4c4487d8a9c070828e41a3d471c5fc4d33cc7a4b8c5b10c54339c6544c13424894947b69544010094fc418efc7195fc3c31ca3d) (d 75 (jU 7475858 0x29c570d5113250a51999c45bc551830a0c0b92a303780f) (d 101 (uHI 0x1ff9be16047234985c7e3f18359e3f23a3da82010145a2d13fb988daa8f) (d 98 (uET 0x1fdef8b0472684e0bc9f9f986b789fa747ea101028e8ea939362b8f) (d 69 (d 14 (jU 10721814 0x6df04cc14723d318734f1e08cf3b6706684d4a014546225968ad5c639d9b11477) (d 67 (uV1 0x987e78b67c844ee324e12656310c09561148362f3231ddc4d21e447) (d 86 (uEe 0x67a785ac27e490088ef269bed671408f1200825e0764e8f85f40a26445133bf021d9488f) (d 11 (d 55 (uRi 0x66b759e14fc18592664d64a4e8d313f3848fb491a91ff456e36a928cac1593096126439549ae8f21ff026b6b1565f) (d 57 (uA4 0x68f879b07b46028b690d79fb932aae4f330d1e676c808ae649eb96e7b2fa2222f) (d 99 (uAC 0x804e2d21212224253d35) (d 110 (jU 12882586 0xe9fc3af827780d40124ef7ca67609ae6c043e61367649ae6103d24ecbc4d34134573b24ef2e4ef1ee9f3ca3f5f49a49a2f) (d 47 (uXX 0x7074fc778faef133c38302499c1a577db44a452bba4c708bcf67b76c9ce09c243f590fe61e5dc70247538a70fc38f) (d 111 (jU 13996574 0x37faf50fd3ccfc4b3c45fc0764d17f73398be5bf9b3963f79a52662f9526261a37e1fb768d9328c0a3173968ce59396517f6d43a8be933a28c8a32f) (d 104 (bKE 0xd6703885056bc6d62e9ec8e1985900226b25140b142c172219b18fa23f8b08b1437256864432c46ec4d8959272c0ae4c51c3104a68630bdc908f9cce8c47d7981f816e035c794bfbcce011c52f9f0d704663c8a9d55354be5bcc2ff8fbc8f6c6a80d51725874daaceab923324664a5fe7a5f4459f0d521aa5e1ec243c4405e3ec29953edeffbd1f9e8651faa637c4797e32ca07c7c9755fd1e5bb8ea54d19b03627b678c7ed96de8f91f28fe78f14e54d1b2365e14824423885fb2beb7f39d397c1b28214b46ca7402df1f10b47913b6c991396c7c0ab658162eb49db22dead2b5ddf459165e2c32ed978b5f3c43cdf86cb8295012d9748862d41b2dfc10cb8f507a41b8d96e845f07fbbdb1d01d17cb93759eb9cb9cbaf365dbf43a43a5e3631e09) (d 114 (d 115 (uHr 0x4781f9f7f5c7c75e3c53eafaec3e53c31ebd2041175c57e8b9e3c7a712f4d6145f) (d 116 (uDw 0x13c3b05e9f8237451a268e462d284d23611d60010bd63d51a3d022d88205f) (d 6 (bKE 0x1acea763b9e0f25c5008601e877a3d88c365fb6d7decf37b5ece5706b6c96972181d5c00047cce7e6934de9eb93d80804734a201806a744f0bdf1a87a95f767376bab2b06470b234b436719196959f9898dd3d6cd0e0a035301e85efa7e3fa090097649646a55864161a148263401844482182049709309482b9fea8110f1399e0511f0081679f06786daa73f1ebe3e2ea5f5c1c8bcb978e15cc4c744bd11a9a78f27b819b3a82a88b3bc1219dbe5b6f7ebef679bdaf672bc6c96972181d5c00047ccebf7a7ae4f602015c301fcdf0e8838a312ecafb67999eaf8be727afbc2e49ee317c4c009e6efa74ae684178652be97d9bf094eb68ad012acc98a508021f15afad3e5385533c48f87c7fb3397c7ef53bd5e2f13add5fc339991c55c3c5e4710083e3f3b9ac6eaf279ca6422117c4d97e29168c46a391e9048a4926944bb2bed9edf1a9e2f9c9ebef0b927b8c5f1300279bbe9d2b9a105e194af2a964bb37da79edf1a9e2f9c9ebef0b927b8cac009e2791be9d2b9a105e19c9e8b845e3d65b8fc353ce658ce218a6ab8a24d8a689912a1b6e0886e6b99835ace4f4c993bc4425c8fc183f970d580352edfc1ab166f2e099234b83322d0810a3442de815244be1e47e2f0bff9e34f9e35c713eaeb32d2279c35d001315cff1c5f4f5420be1bc6e2e129cb47dff27de88ce793d652820ef11e0a2361e1505fc2dfcd938c173e70bab2b25b1b305412543674949318afad3ca8f1e0a035301f05ef0f573eff4f99c27ac1f84c003d3ec479c8e205e0a226261785e365be7a39bd8539f4e2f8f095f54db8ba4883e3c9f8a3e9bc559a9bc9b43423a8eeca4bd7d3dc5da9a5e2a45ea7853cfd6d485e9f5f847b1c51e6f18c6952cd5e18e830bcbf0cc942fd0f03c2b1ac69410c94479539fc6a791e84812a3044e238bf5f1f6fe1d4fd78f16abe9e3e53c31ebd2041175c57e8bdec5e9972850be2043e3c175193457d6691443c09900c428659e10c2e5af8b5f7e7a3ee9e8ae21f80313f9f7ee5f3cbbabd3d56be5abbf34f9ef0c76c5f8626700704b5e3dd5cfcf4cf4fcfa77cf9da8e08e05e169253c3a85e787333cf1ba8e5b007872b3b31dd105e1041e383ff7daed353dc3ebf1f8bd53f4be0ce962f1238f90c88f10080b8dc6629f5ff93de5324120be2740f02204761240511f0684299a7dd97dcf7338dcd64a78b33f8588c9643347a3fc1a1f1f9876b727ac9a77a1084ffc28f81e5a7780067f4020f8c1448e241c0bc8190c80a826904885929144177dd0181100500822948f204147bea2052a4a9290e604020d020abcf02a9a8d0404bbe8e77c3fc3fa73f1ebe3e2eb7ebcd1c99389b8f5f46064f1bfd61e3e3e4f716f6c4c9616366253ae5f83f05e0ff1fc80bc5d17e49a78f1347051213fc20204e49cfdc7c8f6ce0a3642427212c24b9e23f22f81fefee671b97d663fb392c46647e00003e030f93c65723cbc96a0201bc1ec2238e8ef11df4a56207ef118137c01497624dfb1d58ca4dc59e303319923811473c664a54201ad588efa061376f7483a486643037f97c43f223ebeeb71b89afa77d05fc17c9af0b1badd3c1e11ceae277e8a7217c85f2d7e5c487a595cbc5e4f87c9e42e36e54d86b8181a0381b0ac0b0051b8261302201140802900b062090250956c19c2090362235e57) (bKE 0x401d4ee7913e3f9fd7df67cdf6beaf2be3725d2f2c395c0047e57de85c5f4f5f4103e1c9988157cb97b75b655eb68af2d2cc58c22867c714575f29c26a9cfedcfb797af3ef13e713f7116df82f0f9c05dd0010b9cbefe683c9f190417c3ea7d4f2771e36af1db911daff18fc70a2a194f000078f8d8fdd2d4a64cb94080dc1c8cc43a5d158080a55864161b158264110858041182059786211d02da3ea0b)))) (bKE 0xe6743a9dd0487031f1bfa78357abe01a2be50f35ccf0395655c5571acea734d1502a506cafd57e21f2b9cb1544a915f2af8ae62a61f18973a793f729cbf83a60291f13a666a1d38bc90392a26023306670af0c01819c739776ce2bcd4e8a30861b30ce2cc199851cd8f0c817c018f6f79ce4fad5f6802968b23797cc70b10037916701b7d6672fe328b0e219a3c40c1cc75bee8bfe16802968b23788f5918e162006f22ce0337d623b6639897f194587125c24c6c5c4b0bf3f44dfe9f0553e16044f80bd089f337819e11391d193eec57b289c593047ce6cfc180060a41fe61c5191464489f4f89c97920c0830461c587030cc76bfdc518970ecfcf7e0ecc052de2ecccd47670a7a90e54892432d85b34978b01602de4b78fed896f2bcd43b29f91622c76c2db051cd8e0c617bc9714021807a1df0bf5cfffd71c4f4fc6f05a44f386ba002647ec717e688aec20be19def003d6f29ae9fadeb3525887b3816a088207eef7adf2df56f54ca42c501060ebd6811020821718e4e57a758c13c7168044ed2c8602c67795d2c580587a76deb2b8dae573693ac9b4709312981302f64c49d4fde02627ef3272f733d993da7b95d84d87c71d11898b80b85f2645e92e65e45e45e7de4ef756342e42e2f172e781168218920288f80428bc8f75733e3eaffc012147f1645f2f50849c4927c47038e07c2008afa2633afec593e4f9084217c4fb7e5c7be3f39bd37cbeaf2fe0291112fe668190425ed0d11ef25acdb242354161c27c38072df4763dd6193ef95f21c438be2f5ae32bc745e4d1fa3d1fad0d8289a1b4d1822c546bf2b8a85012a34c9853c7bdb4839380403fd8df67b351d390d595871e81405e146253a3605ecf8a23a3b3fc11a9ffe16f007a5bc59e2b7267acece3625b25b898c0be7d1f8300185afa18c58e33b19d8dbc9eb750c1060be32d9ecfcb3f7ff833e012d459f2c8e63f284fe49b926d663984c733e300c4fcbf2cc4cfa67c40e19f4c230be29d8e488f860bf269d4f6bc363802f4d8e339c4ac3dff978958786c62e5d53ba22c045838eccd38cb74c7632dc65b8ab0fc9ce2305e9b1929f245848b0be1eb353a3f05ec783dc7d3e6791fc048a23f9c80c68e8432c91e7a445871c0f88045fa4c44fa3fa3f43e5f22110be2857e77eb9feb6c6e0127b98ca4f1c26eb2938d9547986924cc061a47c26e930984ee4e324fcda6d188c5e28d6e29))))))))) (uX8 0x99b9f12f9a98c2c84e3e6b3499706c7a7e4c344b9b809e5d7060db5670038099868c346e099acbb6eb9709aa3d51c09c127027))))) (d 67 (jU 8589846 0x39e5a1468e4f11ca71c223f32cacd328c768910ac564b158be28ea6eb0f) (uI 0x9c416d55)))))))))
  ⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,⟨r12,r13⟩⟩⟩,⟨⟨r14,r15⟩,⟨r16,⟨r17,r18⟩⟩⟩⟩⟩,⟨⟨⟨⟨r19,r20⟩,⟨r21,r22⟩⟩,⟨⟨r23,r24⟩,⟨r25,⟨r26,r27⟩⟩⟩⟩,⟨⟨⟨r28,r29⟩,⟨r30,⟨r31,r32⟩⟩⟩,⟨⟨r33,r34⟩,⟨r35,⟨r36,r37⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r38,r39⟩,⟨r40,r41⟩⟩,⟨⟨r42,r43⟩,⟨r44,⟨r45,r46⟩⟩⟩⟩,⟨⟨⟨r47,r48⟩,⟨r49,⟨r50,r51⟩⟩⟩,⟨⟨r52,r53⟩,⟨r54,⟨r55,r56⟩⟩⟩⟩⟩,⟨⟨⟨⟨r57,r58⟩,⟨r59,r60⟩⟩,⟨⟨r61,r62⟩,⟨r63,⟨r64,r65⟩⟩⟩⟩,⟨⟨⟨r66,r67⟩,⟨r68,⟨r69,r70⟩⟩⟩,⟨⟨r71,r72⟩,⟨r73,⟨r74,r75⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r76,r77⟩,⟨r78,r79⟩⟩,⟨⟨r80,r81⟩,⟨r82,⟨r83,r84⟩⟩⟩⟩,⟨⟨⟨r85,r86⟩,⟨r87,⟨r88,r89⟩⟩⟩,⟨⟨r90,r91⟩,⟨r92,⟨r93,r94⟩⟩⟩⟩⟩,⟨⟨⟨⟨r95,r96⟩,⟨r97,r98⟩⟩,⟨⟨r99,r100⟩,⟨r101,⟨r102,r103⟩⟩⟩⟩,⟨⟨⟨r104,r105⟩,⟨r106,⟨r107,r108⟩⟩⟩,⟨⟨r109,r110⟩,⟨r111,⟨r112,r113⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r114,r115⟩,⟨r116,r117⟩⟩,⟨⟨r118,r119⟩,⟨r120,⟨r121,r122⟩⟩⟩⟩,⟨⟨⟨r123,r124⟩,⟨r125,⟨r126,r127⟩⟩⟩,⟨⟨r128,r129⟩,⟨r130,⟨r131,r132⟩⟩⟩⟩⟩,⟨⟨⟨⟨r133,r134⟩,⟨r135,r136⟩⟩,⟨⟨r137,r138⟩,⟨r139,⟨r140,r141⟩⟩⟩⟩,⟨⟨⟨r142,r143⟩,⟨r144,⟨r145,r146⟩⟩⟩,⟨⟨r147,r148⟩,⟨r149,⟨r150,r151⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBcj {zF zH zQ zR zT zU zX zY zZz za zb zd ze zfee zg zg1 zh zi zk zl zm zo zpi zs zth zv zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:zmo za zh zo zy)
 (r8:wsP zth zo zg)
 (r9:(zm>=0))
 (r10:zoz zm zth)
 (r11:zor zm zi zk)
 (r12:zvc zl zm zth zi)
 (r13:(zy>=0))
 (r14:(zy<=1))
 (r17:(zzd>=0))
 (r18:zmx zo zd zF)
 (r19:wsP zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))
 (r21:zFV zm zth zi za zR)
 (r22:zrv zo zg za zR zth zm zQ)
 (r23:zlZ zpi za zi zm ze zh)
 (r24:wlq zpi zT)
 (r28:(zg>=0))
 (r30:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))
 (r32:(zs>=0))
 (r33:(((zb=1)/\((za=0)\/(zm>0)))->((zm+1)<=(zk+(2*zi)))))
 (r37:zHk zT zk zi)
 (r43:wkM zg zyy)
 (r44:zA8 zX zk zH za zR)
 (r45:zBK zY zo zg zl za zR)
 (r46:ztz zU zo zg zT za zR)
 (r47:zuJ zZz zo zg zyy za zR)
 (r48:zr4 zX zY)
 (r49:zqB zU zZz zY)
 (r55:(zg=zg1))
 (r56:(zy=zF))
 (r57:(zl<=((2*zs)-zo)))
 (r59:((zs>0)->(zl=((2*zs)-zo))))
 (r60:(zyy=zzd))
 (r61:(((((((((15*zk)-(20*zs))+(3*za))+(6*zd))+(2*zo))-(za%2))+(50*zi))-(2*zb))>=0))
 (r62:(((zg-zyy)%2)=0))
 (r64:((zX%2)=0))
 (r66:((zU%2)=0))
 (r67:((zZz%2)=0))
 (r68:(((zR-zT)%4)=0))
 (r69:(((zg-zyy)-((zg-zyy)%4))<=zv))
 (r76:((-((zU/2)%2))<=zfee))
 (r77:((((zX/2)-((zX/2)%2))<=(zfee+(zU/2)))\/(((zZz/2)-((zZz/2)%2))<=(zfee+(zU/2)))))
 (r79:((((((((((((10*zk)-(7*zl))-zs)+(4*za))+(9*zd))-(7*zo))-(2*(za%2)))+(39*zi))-(6*zb))+(10*zyy))+(5*zv))>=0))
 (r82:(((((((((((3*zk)-zl)-(3*zs))+(2*za))+(2*zd))-(3*(za%2)))+(13*zi))-zb)+(6*zyy))+(3*zv))>=0))
 (r83:((((((((((13*zk)-(20*zs))+(6*za))+(12*zd))-(4*(za%2)))+(52*zi))-(8*zb))+(16*zyy))+(8*zv))>=0))
 (r98:((((((((((((((9*zk)-(6*zl))-(2*zs))+(7*za))+(25*zd))-(14*zo))-(2*(za%2)))+(36*zi))-(9*zb))+(27*zyy))+(16*zH))+(3*zv))+(4*zfee))>=0))
 (r99:(((((((((((23*zk)-(17*zl))+(21*za))+(90*zd))-(51*zo))-(7*(za%2)))+(138*zi))-(72*zb))+(161*zyy))+(10*zv))>=0))
 (r100:zEH ze za zh zo zyy zg)
 (r101:zYa ze zo zd zzd zg1)
 :0<=(((((((((((0+(1*zk))+((-1)*zl))+(1*za))+(2*zd))+((-1)*zo))+((-1)*(za%2)))+(5*zi))+((-1)*zb))+(2*zyy))+(1*zv))+(1*zfee)):=by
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
   wn2
   om5
   wvW
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zgi
   om2
   om0
   wyp
   om2
   om2
   om2
   zpE
   zsg
   zaJ
   zsg
   zaJ
   zsg
   zaJ
   r5
   (wnt r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (om3 r14)
   r17
   (om9 r18)
   (wku r18)
   (om4 r19)
   (om1 r19)
   (wxU r20)
   (zkD r21)
   (wjR r22)
   r28
   r32
   (wyN r37)
   (wpK r43)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (zca r47)
   (wsB r48)
   (wnT r49)
   (wjl r55)
   (wjI r55)
   (wjl r56)
   (wjI r56)
   (zk6 r57)
   (wjl r60)
   (wjI r60)
   (zht r61)
   (zfZ r62)
   (ww9 r64)
   (ww9 r66)
   (ww9 r67)
   (xjQ r69)
   (xag r76)
   (qZm r77)
   (by clear*-r79;omega)
   (jaE r82)
   (by clear*-r98;omega)
   (jnj r99)
   (qxn r100)
   (jgU r100)
   (by clear*-no;omega)
   wjV
   zJz
   zJz
   zzT
   wxS
   xbh
   zL8
   (by clear * -;omega)
   om6
   zta
   qFT
   zJz
   jth
   om6
   joC
   zzT
   jm2
   jt3
   jek
   xly
   jkW
   (by clear * -;omega)
   zqu
   xAZ
   zBX
   jr2
   qqT
   jrg
   zZS
   wwu
   zzT
   jeE
   (by clear * -;omega)
   (by clear * -;omega)
   xIU
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   zKf
   (by clear * -;omega)
   qt4
   qc5
   xvs
   jhV
   qub
   (by clear * -;omega)
   xc5
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   xwk
   (by clear * -;omega)
   (by clear * -;omega)
   xJk
   (by clear * -;omega)
   (by clear * -;omega)
   qwS
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   zPT
   jr2
   zQM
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
   wn2
   om5
   wqp
   wri
   wlh
   wog
   wnx
   wjO
   wjP
   wrx
   wqM
   om2
   om0
   wyp
   om2
   om2
   om2
   wzY
   zpE
   zaJ
   zsg
   zaJ
   zsg
   zaJ
   r5
   (wnt r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (ws1 r12)
   (om3 r14)
   r17
   (om9 r18)
   (wku r18)
   (om4 r19)
   (om1 r19)
   (wxU r20)
   (wjR r22)
   r28
   (wuc r30)
   (wrY r30)
   r32
   (wyN r37)
   (wpK r43)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (zca r47)
   (wwh r48)
   (wsB r48)
   (wnT r49)
   (wjl r55)
   (wjI r55)
   (wjl r56)
   (wjI r56)
   (zk6 r57)
   (zgB r59)
   (wjl r60)
   (wjI r60)
   (zfZ r62)
   (ww9 r64)
   (ww9 r66)
   (ww9 r67)
   (zg0 r68)
   (xjQ r69)
   (xag r76)
   (qZm r77)
   (jaE r82)
   (by clear*-r98;omega)
   (jnj r99)
   (by clear*-no;omega)
   zof
   zJz
   zzT
   zzT
   zL8
   om6
   zta
   zdw
   zBX
   joC
   xLr
   zzT
   jDz
   jm2
   zZS
   jek
   jth
   zJz
   (by clear * -;omega)
   (by clear * -;omega)
   xyH
   zKd
   (by clear * -;omega)
   wyV
   wwu
   qFT
   zcE
   zqu
   zBX
   xbh
   qrp
   qOi
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om8
   om8
   wxS
   zdw
   (by clear * -;omega)
   xJk
   qRW
   ze9
   zkF
   jAF
   xJk
   xzI
   (by clear * -;omega)
   xn0
   xaV
   (by clear * -;omega)
   (by clear * -;omega)
   qlG
   xvs
   qc5
   qwS
   xly
   (by clear * -;omega)
   jcg
   jHJ
   qRW
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   jyw
   (by clear * -;omega)
   (by clear * -;omega)
   jH3
   (by clear * -;omega)
   (by clear * -;omega)
   jcS
   (by clear * -;omega)
   jno
   wjV
   (by clear * -;omega)
   (by clear * -;omega)
   xzh
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   qYG
   (by clear * -;omega)
   (by clear * -;omega)
   xEb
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
   jzK
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   jni
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   jo4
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
   wn2
   om5
   wqp
   wri
   wlh
   wvW
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zgi
   wrx
   wqM
   om0
   wyp
   om2
   om2
   om2
   wzY
   wzY
   zpE
   zaJ
   zsg
   zaJ
   zsg
   zaJ
   r5
   (wnt r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (ws1 r12)
   (om3 r14)
   r17
   (om9 r18)
   (wku r18)
   (om4 r19)
   (om1 r19)
   (wxU r20)
   (wjR r22)
   r28
   (wuc r30)
   (wrY r30)
   r32
   (wyN r37)
   (wpK r43)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (zca r47)
   (wwh r48)
   (wsB r48)
   (wsd r49)
   (wnT r49)
   (wjl r55)
   (wjI r55)
   (wjl r56)
   (wjI r56)
   (zk6 r57)
   (wjl r60)
   (wjI r60)
   (zfZ r62)
   (ww9 r64)
   (ww9 r66)
   (ww9 r67)
   (zg0 r68)
   (xjQ r69)
   (xag r76)
   (qZm r77)
   (by clear*-r79;omega)
   (jaE r82)
   (jnj r99)
   (jwu r101)
   (by clear*-no;omega)
   zzT
   zJz
   zL8
   zRa
   om6
   wwu
   (by clear * -;omega)
   jrg
   zcE
   zqu
   om8
   jyM
   xAZ
   qZy
   (by clear * -;omega)
   jyw
   xAZ
   wxS
   (by clear * -;omega)
   qrp
   qZy
   wjV
   qZy
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   qK6
   qOi
   (by clear * -;omega)
   xfJ
   zdw
   zPT
   xJk
   zZS
   jcS
   xcM
   jBZ
   xJd
   zZo
   xly
   zJz
   ze9
   (by clear * -;omega)
   qwS
   (by clear * -;omega)
   jCf
   qRW
   (by clear * -;omega)
   (by clear * -;omega)
   xu8
   qWC
   xA8
   (by clear * -;omega)
   qRi
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   xJC
   jBZ
   (by clear * -;omega)
   jzK
   qt4
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   jbO
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   jni
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   xcM
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   xEb
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   jaz
   (by clear * -;omega)
   xXw
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   jtE
   (by clear * -;omega)
   jdS
   jvn
   xxz
   xzh
   (by clear * -;omega)
   jII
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
   xbh
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   xc5
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   xn0
   (by clear * -;omega)
   (by clear * -;omega)
   jII
   xJd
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
   jbO
   jIw
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   jni
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   jEW
   (by clear * -;omega)
   jo4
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
   zzT
   zof
   zZS
   (by clear * -;omega)
   qYG
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   zL8
   qFT
   xLr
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
   wn2
   om5
   wqp
   wlh
   wvW
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   wqM
   om2
   om0
   wyp
   wlI
   om2
   om0
   om2
   om0
   om2
   om0
   wzY
   zpE
   zaJ
   zaJ
   zsg
   zaJ
   r5
   (wtJ r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (wxN r11)
   (zke r12)
   r13
   (om3 r14)
   r17
   (om9 r18)
   (wku r18)
   (om1 r19)
   (wrn r20)
   (wum r21)
   (wjR r22)
   r28
   (wuc r30)
   (wrY r30)
   (wsT r37)
   (wpK r43)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (zca r47)
   (wnT r49)
   (wjl r55)
   (wjl r56)
   (wjI r56)
   (zk6 r57)
   (wjl r60)
   (wjI r60)
   (qOg r61)
   (zfZ r62)
   (ww9 r64)
   (ww9 r66)
   (ww9 r67)
   (zg0 r68)
   (xjQ r69)
   (xag r76)
   (qZm r77)
   (by clear*-r79;omega)
   (by clear*-r82;omega)
   (by clear*-r83;omega)
   (by clear*-r98;omega)
   (by clear*-no;omega)
   zof
   om6
   zcE
   zJz
   zzT
   wjV
   zJz
   qFT
   qKX
   om6
   wxS
   zKd
   zRa
   ze9
   qFT
   zqu
   qwS
   zBX
   xbh
   wwu
   wjV
   jBm
   zJh
   xcM
   qOc
   zdw
   (by clear * -;omega)
   xiE
   xn8
   zKf
   (by clear * -;omega)
   wjV
   (by clear * -;omega)
   xEb
   jfz
   (by clear * -;omega)
   zQM
   (by clear * -;omega)
   xYZ
   qc5
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   xA8
   (by clear * -;omega)
   (by clear * -;omega)
   jdS
   (by clear * -;omega)
   xeJ
   (by clear * -;omega)
   jcS
   qt4
   (by clear * -;omega)
   (by clear * -;omega)
   xXw
   jlx
   (by clear * -;omega)
   qlG
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   jCf
   jEW
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   xyH
   xyH
   ze9
   xHE
   qrp
   jrg
   xxz
   zZS
   (by clear * -;omega)
   xvs
   qRE
   (by clear * -;omega)
   jIw
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   xeJ
   (by clear * -;omega)
   (by clear * -;omega)
   jnl
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   jHJ
   jEW
   qYG
   jo4
   xly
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
   zNI
   qcg
   wn2
   om5
   wog
   wnx
   wjO
   wjP
   zgi
   zbn
   zfj
   wyF
   zlV
   zj4
   wyR
   wqM
   om2
   om0
   wyp
   om2
   om2
   om2
   om0
   wzY
   wzY
   zpE
   zaJ
   zsg
   zaJ
   zsg
   zaJ
   r5
   (wtJ r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (wxN r11)
   r13
   (om3 r14)
   r17
   (om9 r18)
   (wku r18)
   (om4 r19)
   (om1 r19)
   (wrn r20)
   (wjR r22)
   (wzG r23)
   (wjo r24)
   r28
   (wuc r30)
   (wrY r30)
   r32
   (zOA r33)
   (wsT r37)
   (wpK r43)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (zca r47)
   (wwh r48)
   (wsB r48)
   (wsd r49)
   (wnT r49)
   (wjl r55)
   (wjI r55)
   (wjl r56)
   (wjI r56)
   (zk6 r57)
   (zgB r59)
   (wjl r60)
   (wjI r60)
   (qJ2 r61)
   (zfZ r62)
   (ww9 r64)
   (ww9 r66)
   (ww9 r67)
   (zg0 r68)
   (xjQ r69)
   (xag r76)
   (qZm r77)
   (by clear*-r79;omega)
   (by clear*-r82;omega)
   (by clear*-r83;omega)
   (by clear*-r98;omega)
   (by clear*-r99;omega)
   (by clear*-no;omega)
   om6
   zL8
   zta
   xLr
   (by clear * -;omega)
   zdw
   zBX
   joC
   zzT
   jDz
   jm2
   zZS
   jek
   jth
   zJz
   (by clear * -;omega)
   (by clear * -;omega)
   zzT
   zRa
   xyH
   xbh
   wjV
   zRa
   qwS
   xAZ
   jr2
   zBX
   qqT
   wxS
   jaw
   (by clear * -;omega)
   zdw
   qc5
   jJj
   xly
   om8
   qK6
   zPT
   qlG
   (by clear * -;omega)
   qOi
   (by clear * -;omega)
   zZS
   (by clear * -;omega)
   (by clear * -;omega)
   qc2
   qOc
   (by clear * -;omega)
   xaV
   jBZ
   xJd
   xn0
   (by clear * -;omega)
   qc5
   (by clear * -;omega)
   wwu
   (by clear * -;omega)
   xfJ
   (by clear * -;omega)
end ProximityPrize.SubmissionBinaryLower.uhf
end
section
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open ubP
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev wtR:=(uM 0x4e08259)
private abbrev znH:=(uA 0xba4255)
private abbrev zeG:=(uAF 0x489048123104805f)
private abbrev zqN:=(uE 0xae4640415e)
private abbrev zae:=(uE0 0xfc6383f186980f1a3f47c744ae3c91cb6974889)
private abbrev wvD:=(uCR 0x95e11c2f318101614bd5e45542c9e15594ba479)
private abbrev zF4:=(jU 4233992 0x78810447d91c7)
private abbrev zEI:=(uE0 0xfc6383f186980f1a3f47c354ae3c91cb6974889)
private abbrev zEu:=(jU 6359700 0x3f60f1fb31383d897e8e62d2a3c034d46e950a3c3)
private abbrev zEA:=(d 80 zF4 (d 84 wtR (d 4 zEI zEu)))
private abbrev zD7:=(uUr 0x40f10204afb108ae53948f)
private abbrev zGN:=(uN3 0x3f02c69968fe8f196000b70cf9077)
private abbrev zMZ:=(uUr 0x7d0b998244bb8ce573cabe8f)
private abbrev zva:=(uAF 0x4095c4129b009080)
private abbrev zoL:=(uP0 0x49f0389063023f4777fd68f)
private abbrev zeR:=(uIU 0x1c840e200980057b05013fca2bbe)
private abbrev zD4:=(uHW 0x8e4042404943436551)
private abbrev zKc:=(uIF 0x86d03411c0799c272501)
private abbrev zCZ:=(uB 0x5550087)
private abbrev zCf:=(uE3 0x7fff27e0f8e9c7abf47f73624c3124500d57e3d7a3902679c1)
private abbrev zzZ:=(uAu 0x3a72de3874e3d77d2ef80006c98f066c9a33febc8105f)
private abbrev zD2:=(d 60 (uAo 0x1bd39f6adf86f9a4da5f7f7c6c6c5cfecd06c9918d915332d936bb6869711) (uDX 0x23e9a6cbf35228bfc47ed47ae352f7fc4e918387e7d72d0d49c8e1e0298f91e9eaecb059f))
private abbrev zyZ:=(uIG 0x8e404180404943436551)
private abbrev zL5:=(d 7 zCZ (jU 3187468 0x86ca4f721212c0300161))
private abbrev zGD:=(uCu 0x8f60e872169c18c41)
private abbrev zNp:=(jU 6394510 0x72fe1f94ddfcc72c171e005b059b83b)
private abbrev zOe:=(d 4 (uNs 0xfa3388c27161c52763145a570c8e2ca5e51) (uNs 0xfa3388c27161c52763145a57009e2ca5e41))
private abbrev zF0:=(jU 4266638 0xc7f86b778c80175591d1e12c84f)
private abbrev zMF:=(uKw 0xf5e3c7e66efec0f705c780534a73712427)
private abbrev zGK:=(jU 5317264 0x1a1f2c0fbe57cd0622dd5218c855fd141)
private abbrev zEx:=(d 4 zGK (uMM 0xd0f9607df2be683116ea90000c855fd121))
private abbrev zF9:=(s 5 8 19 0x684b20e08060216167e12121836a6421336f21)
private abbrev zKA:=(uBX 0x168dd1afc621c9160cd9b165e1e3264d1224764fcf9b24e45c99f9)
private abbrev zTE:=(uON 0x2c8dc8d7e310e78b066cd8b17878c99f446e48c9a192599)
private abbrev zJo:=(uF7 0x35acfc498ae5a31eb5ef36ae5d1301c48b16c55bfe1)
private abbrev zMi:=(uJu 0x17d55ff0159118879b3d0b03015d87d17bb01011525131f03615bf1b6f5b212122025d1)
private abbrev zSA:=(uBV 0x24fbc58cdcc69f39d09c2a89865f11f8029)
private abbrev zNT:=(uFk 0x17df3f8727fcf2f0f47fc774353413cb113943f31b131342001247119)
private abbrev zOU:=(uCR 0x95e11c2f318101614bd3e55542c9e15594ba479)
private abbrev zF3:=(uAc 0x2688c232650441)
private abbrev zMH:=(uVB 0x3055f594c04a4aee695d6ba8f)
private abbrev qeW:=(uF8 0x1d2efdbf2d187166fd3c1023b4e2d0e141027f1)
private abbrev zVr:=(uBo 0xceecf0f0d259b063974de6d0ac3f6684b656ce84021)
private abbrev zXx:=(uLS 0x32d37a7b8fb917c98d18f28c1818b9798e39b18080928ea48791ec79b16df393b971a0a0a1019d184ea1ad)
private abbrev zK7:=(uEk 0x41e110387409010040210402488a3c442b)
private abbrev zzS:=(uA 0xb44062)
private abbrev qaG:=(uAc 0x2468c232750441)
private abbrev zNa:=(uA 0x837d57)
private abbrev zMb:=(uA 0xbf4258)
private abbrev zUw:=(uYN 0x1c4a73b3c62204a1fd5e4)
private abbrev zDm:=(uO 0x834)
private abbrev qbF:=(uCt 0x10e228b8942013a748421)
private abbrev qpu:=(uHS 0x1320c189111554285635)
private abbrev qpd:=(uBg 0xf9e1e2037a70f49e41f0545d2c55dfa69)
private abbrev qfl:=(jU 4236039 0x3d210c23273af)
private abbrev zYc:=(uIa 0x1fb0785aa426f93a1f87a931c3f118871939f0f59)
private abbrev qnZ:=(uCu 0x2234008a11d1d40841)
private abbrev zSN:=(uB 0x5550485)
private abbrev qeN:=(uAz 0x80cf4825d)
private abbrev qd2:=(uA0 0x108524010481231048461)
private abbrev qnr:=(uA 0xb84956)
private abbrev zVq:=(uKw 0x7e3c799c3f5998f3f8009e94e7791242b)
private abbrev wwB:=(uU 0x96c010481231048063)
private abbrev zkO:=(uO 0x836)
private abbrev wyE:=(jU 5278347 0xf93243c28171cf93bda3)
private abbrev zlf:=(uBe 0x2442049d)
private abbrev zqK:=(jU 4233995 0x3f3ec060909f0ef1a7f1)
private abbrev zkH:=(jU 4233995 0x3f3ec06090970ff1a7f1)
private abbrev zsO:=(uIg 0x1fe7f783361c9a5c101fb4e2d5e0c102bf1)
private abbrev zv9:=(uN3 0x7f9fd1e33c07acbfb0670b1d5e23f1)
private abbrev zsE:=(uI 0x808d7d57)
private abbrev zpJ:=(jU 4233991 0x1f2231067b1df)
private abbrev zyG:=(uAF 0x4390a59209194041)
private abbrev znC:=(uIg 0x1fe7eb9b361c5a7c101fb4e2d5e0c102bf1)
private abbrev zyk:=(d 15 (uA8 0x7f9fae6cd8712052e0829160440f1e40421c1837f1) (d 12 znC (jU 6331030 0x3fcfd0f61d8703cc29711621c4423c8b41a1c6215c79)))
private abbrev ztH:=(uPp 0xdf00018c5f8fca33dc8f)
private abbrev zxu:=(jU 4227599 0x7b3ce18030222c738120e3c1)
private abbrev zxV:=(uBb 0x10b0724088402310094be3d)
private abbrev zyz:=(uL 0x36d5)
private abbrev zqZ:=(jU 7414417 0x865c94dc7df2eb0e1708e290081040414ff81)
private abbrev ztD:=(uAF 0x42246cc2912c8050)
private abbrev zBS:=(uUq 0x3f3ec040055e2bd234fd3f1)
private abbrev zvk:=(uDz 0x4fb6feb9382f0b82e13f79b945d28e2424e93c10accbd87cdc9d)
private abbrev zp0:=(uF8 0x7f9fde0c9830eaf0407e5e7169fe20c102bf1)
private abbrev zsw:=(uCW 0x9f6dfd72705e1705c27ef3728ba51c4849d1b8395997b0f94ac9d)
private abbrev zAW:=(d 17 (uUq 0xdf0001007f8fca32ebcc8f) (jU 3181200 0xe287c001401d8f0b079f158723))
private abbrev zAl:=(jU 6331029 0x9dfdb2609880d634445811c474d46884e9f129f41a67f)
private abbrev zBm:=(jU 4233998 0x1e48f8000c119cc10ff1a7f1)
private abbrev zBM:=(s 4 9 12 0x22a00843d82940a4400aa050240)
private abbrev zw7:=(uCs 0x812027804123202c214725334e31)
private abbrev zqp:=(jU 7377436 0x9f8f43d3935c5c0f3c3c27bc03d700b6a3ea03d07885193c04dc23eaac85)
private abbrev zxQ:=(uPs 0x6f38210cd0671431fe711f)
private abbrev zBQ:=(uF3 0x1f9d1fb1e70cf01f9f4fcd5d0792391ddf674889)
private abbrev zqW:=(uA 0xb44061)
private abbrev zoj:=(jU 4233991 0x1e604107fa1cf)
private abbrev zcK:=(uM 0x4f4825c)
private abbrev zlg:=(uAc 0x2548b232710441)
private abbrev zyc:=(jU 4231947 0x29f3e04c24530ee69b9)
private abbrev zqj:=(uYW 0x5cf9f04c24a6133a788f9f99e9)
private abbrev zpR:=(jU 4233991 0x1e604107f99d7)
private abbrev znV:=(d 95 (d 4 zlg (uYW 0x5cf9f04c249e173a788f9f99e9)) (jU 4231947 0x29f3e04c244f0fe69b9))
private abbrev zod:=(jU 6357517 0x3f0161931607fc3cc107da2c28f)
private abbrev zvm:=(uU 0x91914c04020110844c)
private abbrev zdV:=(jU 6390290 0xe87e2c7c0c6df0f8320101f1974e86b05020ae1)
private abbrev zuB:=(d 15 zod (uC4 0x3f8a1d390987befcc936203ec07500862fb028c9abf1))
private abbrev zkR:=(jU 6359566 0x7e16c9c5c7fd1e70301317170b1f)
private abbrev zmb:=(uO2 0x53f133c9920e792f083853db14efd212f825c25e2ca029048792f7726d92669b65b241eb58405d24933)
private abbrev zhf:=(uA 0x847e56)
private abbrev zwJ:=(uCy 0x64df5f8b31f8c66d3e03d3cf105f59484992909f385c6e1)
private abbrev zzy:=(uGv 0x7320fcbf47c73e1c3b33f207c9f648af2e284a41267e79524802791)
private abbrev zuu:=(uAe 0x3ebf8798fc637e3d1e9e42fa12a6d38f3f38023dc0922b)
private abbrev ztw:=(uJb 0x3f9b99c4f03cd8b3f0fe3f9c652552b2539de8655)
private abbrev zna:=(uHl 0x3a7f3b09626c7253c202e4b0483cf4083702e0df9)
private abbrev zpp:=(jU 6394512 0x1d3f9fcc4d8e5a78407d89f2d2c0b840af9)
private abbrev ztk:=(jU 6328982 0x1f3f9d921c98707b4f20bc872447a2e19b85c8563d)
private abbrev zr7:=(uHi 0x7cde8f192e30c33c70cf47ce610b9638e98e6bcf14215f1)
private abbrev zwb:=(uCy 0x1f5f8b31f8c66d3e03dc7882f9c6524a4c9484f9c2e3725)
private abbrev zpy:=(uGv 0x83f2fd1f1cf870eccfc81f3cc915e3c38a12720933f3ca924013c99)
private abbrev zsf:=(uFY 0x271c603c69a5c78c82171c868433e0287f)
private abbrev zxb:=(uDM 0x6279dc6078d34f96829715e1f33b96205228aeb9)
private abbrev zp1:=(uJc 0x8e607989e978130917c8f9389a73312201352579)
private abbrev zkC:=(jU 6328982 0x1f3f9d921c98707b43a20bc87847a3e119c05c6e3d)
private abbrev zsC:=(jU 6328983 0x1f3f9d921c98707b43a20bc87847a2e199c05c8563d)
private abbrev wvu:=(uFY 0x271c603c69a5c78881005d068433c0287f)
private abbrev zni:=(uXG 0xefe14faaf09b0af4af0ef6773f3b12b0f30833af00a00a3571834411a744114116157833af20a20a67)
private abbrev zwA:=(uFk 0x7fc31579cb830703434ff4742201a0a535f32f51fd2005a2a572b9)
private abbrev zs0:=(uE0 0x11c603c69a5c78881005d164733c02848857)
private abbrev zeb:=(uAF 0x4cd0482629048062)
private abbrev zpK:=(uCM 0x5044859245ca9632)
private abbrev zdK:=(s 6 8 11 0x88408180a7418043846381)
private abbrev zsz:=(uE 0x8a6b424865)
private abbrev zpX:=(uDL 0x1a7a2f97d1633430c177c4f9a0410808a09f56dbc4)
private abbrev zsb:=(jU 5347983 0x3f1fc1a325c70e9cb92e99b28fce2fd9af)
private abbrev zxt:=(uB 0x56d0087)
private abbrev wxE:=(uGJ 0xf4f7f8f0b4b38bef178178b3b0000232b1b571b53435b3b20203f34)
private abbrev zxl:=(d 18 (uIo 0x74f7f1c29d0a6fe0915282e29d00016891d63d4a15a7481067) (uF6 0x1d2df87e9ef0d31c751c698bb0cf25c2b00c7d9e6ecaca8134b))
private abbrev zi2:=(uA8 0x7d5f2d19e70bc9705daf05daf48811da71e9c78b2ba00af)
private abbrev zqS:=(uDt 0x1fa6e30c34c07e16fe3cf3fc7244a91a9355f3d5053ca9)
private abbrev wy3:=(uGE 0x73d71605e2d2d2e5e2c2cac08096d05a4ef676460020025f)
private abbrev zjc:=(uA9 0x1bf32f33edf0bc3f3cbaf09e7f974e7c3931e6e78ff0c18bfaf2fefc7fa64cacdd)
private abbrev zwe:=(d 4 (uGQ 0xbe8eff9f84ce6134b89e267301008865311dea466a345acce642210fc6411) (uIw 0x791dfe7c2cec2d2e2f167600004656247ae36a686b67640403f34))
private abbrev zCD:=(jU 6357641 0x3e2c57e15e001504cc0f)
private abbrev zwI:=(uGk 0x7a303c4cc7eae189d317c1793486729b5)
private abbrev zs1:=(uQZ 0x73d71605e2d2d2e5e208848096d05a4ef004a60020025f)
private abbrev zFx:=(uDU 0x9faff17097161e160676c9e53da7cb5b020217f2e2e71e8bd1fd34f27d911119f83f3f)
private abbrev znA:=(jU 9542174 0x5f63fdf37dfe5e1870c582aedb71e7c83f2539e6c029014b2bd19ef889f38f1680fde6c829414e7)
private abbrev zA6:=(uG8 0x187f7bcf94f263e6261efd3d4f263e600008ea64ce6d64e3dde398f9a0201f3a19)
private abbrev zAz:=(jU 9574933 0xff9f1f9343391efa39f80d05299108b0885e4d03fc0b44159a57)
private abbrev zFW:=(uAz 0x83411cc5b)
private abbrev zFT:=(jU 4233991 0x83c0843a1bf)
private abbrev zId:=(uA 0xb24057)
private abbrev zt7:=(uM 0x435cc5b)
private abbrev qda:=(d 80 zt7 (uYa 0x1eee807008c28727b414a2608d6573ebe4))
private abbrev zPB:=(uE 0xa74641415e)
private abbrev zZh:=(uY2 0x59e62989675d52168380f1af5f881)
private abbrev zXZ:=(uRJ 0xc1482400811084210d85102d0b558260e009058712c41b46dc)
private abbrev zOD:=(uM5 0x3028581c068340a3216841480b01e84183d202210a10483101)
private abbrev zZH:=(jU 6363662 0xc1f8cb2cc7dd14d865bf5f481)
private abbrev zXf:=(uN3 0xf62c3f196598fb8002bc1cbf8877)
private abbrev zZu:=(uMJ 0x3e3c3cbcd6b0f3cbe002fe5f908579)
private abbrev qgs:=(uVO 0x160fc3162c63d0107da2820e)
private abbrev qtK:=(uJV 0x846a908c4a3f9d6561c92aedca1e449)
private abbrev zWs:=(uIe 0xc23ad108e32cff3082cb1d07927836f31104fc899)
private abbrev qdg:=(uQU 0x1833a6b0e1933f4616936e22b89a7c421de90a9)
private abbrev quG:=(d 12 (uAd 0x311ec9e239acfe3c42d67263d175b74f213087f44d) (jU 6357400 0xc23ad108e32df3082cb1d0791f010dbcc44047c899))
private abbrev qsU:=(uZS 0x2c7e6b5878fb5800ae1be43b)
private abbrev zWQ:=(uCc 0x8ca152158e19a1)
private abbrev quh:=(d 19 qgs (uN3 0x471a1f8cb28021f010051ae2077))
private abbrev qw4:=(uNg 0xe9ddbca87d55400ceb72233)
private abbrev qsG:=(jU 4233992 0x797d88843a1bf)
private abbrev zPC:=(uB 0x5410485)
private abbrev xb1:=(uSG 0x127b3b81c040628210413c114215c217c41)
private abbrev qsQ:=(uP 0x5c4a810b8)
private abbrev qSj:=(uM 0x421c255)
private abbrev qRz:=(jU 5311118 0x1f3e3a15311e8b47e042d5683c)
private abbrev qxX:=(uIE 0x8110044211190c7314)
private abbrev xoL:=(jU 6363661 0x1fa1632c731ec21b5f0df9106f)
private abbrev xes:=(uA 0x826653)
private abbrev xjE:=(uPz 0x1f50882231e50401c0c241bf2ce2)
private abbrev xeE:=(uEg 0x8741404a40707b4846421318)
private abbrev qRt:=(uB6 0x1c0bb160e9eb86cc491a)
private abbrev qGc:=(uAU 0xc020a761606a766661a2a960)
private abbrev qNj:=(jU 7475614 0x1e546fba37c5309d2709de9fb277a8a0a4c4f062906f08d12047afb4f3277d7bf45bc)
private abbrev qhV:=(uCU 0x7e0469acc043c78400b886fd04c37)
private abbrev xjr:=(uAk 0x8b424242407211202a4c7014222a)
private abbrev xkV:=(uBb 0x8f018121856442488e2620)
private theorem wyU {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) -> False) (r:known c (follow g i true) -> False) (h:known c g):False :=
 (choose h i).elim l r
private def Fax : RArray Formula := (b 52 (b 26 (b 13 (b 6 (b 3 jVmX (b 4 (l (q (jVp~wf0~jVR))) (b 5 (l (o VVb (q (jVf~whp~jVU)))) zfM))) (b 9 (b 7 (l (q (jVV~whp~jVI~jVB))) (b 8 (l (o zl9 (q (jVs~wf0~jVN~jVD)))) (l (q (qa0~wjS))))) (b 11 (b 10 (l (q (jVX~zEm))) (l (q jVzC))) (b 12 (l (o (q (jVm~qfs)) (q jVzD))) (l (q VRs)))))) (b 19 (b 16 (b 14 Vmc (b 15 (l jVmY) (l (q (a (jVd~wfR) (v 4)))))) (b 17 (l (q jVmZ)) (b 18 (l (o (q (jVw~whr~jVY)) jVma)) (l (q (a (jVa~jV5) (m 4 wfR))))))) (b 22 (b 20 (l (q jVmb)) (b 21 (l (o (q (XcS~xAS)) jVmc)) wvA)) (b 24 (b 23 (l (q (jVv~whp~jVI~jVW))) (l (o zf5 (q (jV9~wf0~jVN~jVx))))) (b 25 FCd (l jVmd)))))) (b 39 (b 32 (b 29 (b 27 (l jVme) (b 28 (l jVmf) (l (q XmE)))) (b 30 XiJ (b 31 VRl qHq))) (b 35 (b 33 zfR (b 34 (l (q (Xm3~zib~whJ))) (l (q (jVD~jVx~zd3~wgN))))) (b 37 (b 36 (l (q (wf0~jV1~wj6))) (l (q (jco~wj7)))) (b 38 wv8 (l jVl6))))) (b 45 (b 42 (b 40 FH2 (b 41 zBo FYy)) (b 43 wmc (b 44 ws5 zD1))) (b 48 (b 46 (l (q (jVt~wf1~jVj))) (b 47 (l (q (a (jV1~wgh) (v 0)))) (l (q jVmg)))) (b 50 (b 49 (l jVmh) (l (o (q (wf0~jVR~jVN)) (q (wf0~jVR~jVD~wi6))))) (b 51 (l jVmi) (l (q (a (a (a (jV1~jVi~jVB) (v 4)) jVZ) (v 3)))))))))) (b 78 (b 65 (b 58 (b 55 (b 53 (l (q (jV3~jVz))) (b 54 (l (q (jV5~jVu))) (l (q (xuj~zh7))))) (b 56 (l (o zuZ (q (jV4~jVd)))) (b 57 (l (o zuZ (q (qkn~jVa)))) wss))) (b 61 (b 59 ww3 (b 60 (l jVmj) (l (o zts (q (jVR~jVB~wj3)))))) (b 63 (b 62 zP0 (l (q jVzE))) (b 64 (l (q jVzF)) (l (q (a (a (a (a (a (v 6) jV1) wj6) jVE) jVB) wkl))))))) (b 71 (b 68 (b 66 (l (q (a (a (a (a (a (v 9) jV1) jVi) whF) jVB) (v 4)))) (b 67 (l (q (jVC~jVt~jVh~wgG~jVD~jVY))) xDb)) (b 69 xt6 (b 70 xqE xsZ))) (b 74 (b 72 (l (q jVmk)) (b 73 (l jVml) (l jVmm))) (b 76 (b 75 (l (o (q (qUJ~wj6~zQu)) (q (qUJ~wlS~qeE)))) (l (o (q (wj7~zhT~jVe~jVG)) (q (jVh~wfR~jVl~whF))))) (b 77 (l (o (q (woT~zy6~jVe~jVG)) (q (jVS~wgG~jVi~whr)))) (l (q XnO))))))) (b 91 (b 84 (b 81 (b 79 (l (q (Xdd~jV0~jVJ~wjq~jVe~wkw~jVH))) (b 80 qzX (l (o (q (jVD~jVt~jVC~jVh~wgG~jVY~jVM)) (q (a (a (a (a (a (zss~jV1) (v 9)) jVi) whF) (v 4)) jVo)))))) (b 82 zh3 (b 83 (l (o (q (jV2~wmX~jVI~jVm~jVB~jVx~jVg)) (q (wk7~jVN~jVX~jVD~jVW~jVT)))) (l VRP)))) (b 87 (b 85 jVmn (b 86 (l (o (q (jVN~jVs~wf0~jVD~jVq~jVM~jVr)) (q (zCP~jVV~whp~jVB~jVK~jVo~jVc)))) (l (o (q (a (zXv~qeE~jVF~jVY~wiI~whX~jVl~jVr~jVJ) (v 1))) (q (a (a (a (a (a (a (a (a (jVT~zy6) (v 7)) (v 4)) wiA) wiq) jVS) jVc) jVG) jVe)))))) (b 89 (b 88 (l (o (q (zXv~jVx~jVt)) (q (jVT~jVW~jV1)))) (l (o (q (zTe~jVE~jVl~jVg~jVo~wfR)) (q (a (a (a (a (a jVI (v 5)) jVS) jVT) jVM) whr))))) (b 90 (l (o (q (a (a (a (a (qqD~wjq~zd3~wgN~jVJ) (v 5)) jVe) jVM) jV0)) (q (a (a (a (jVW~wkN~zib~whJ~jVG~jVE) (v 1)) jVo) jV4)))) (l (o (q (zCP~jVg~jV1~jVi~jVP~jVE)) (q (a (a (jVN~jVT~jVt~jVh) (v 3)) (v 5))))))))) (b 97 (b 94 (b 92 (l (o (q (a (a (a (jV2~qe4~jVN~zCy~jVb) (v 7)) jVB) wkl)) (q (qFG~jVI~zh7~jVO~jVF~jVD~wi6)))) (b 93 (l (o (q (zXv~jVJ~jVl~wkw~jVb~wiI)) (q (jVT~jVG~jVS~wlU~jVO~wiA)))) (l (o (q (a (a (a (a (a (a (a (a (a (v 5) (v 7)) jVB) wkl) zu6) woT) jVr) jVG) jVT) wgG)) (q (zTT~jVF~jVD~wi6~zxj~wlS~jVc~jVJ~jVg~whF)))))) (b 95 (l VQa) (b 96 (l (o (q (a (xVX~jVi~jVU~jVJ) (v 4))) (q (wf0~jVh~jVR~jVG~jVY)))) (l (o (q (qeG~wgT~jV9~wf0~jVB~zib~wj6~zQu~jVJ)) (q (jVR~wgF~jVv~whp~jVD~zd3~wj7~zhT~jVG))))))) (b 100 (b 98 (l (o (q (qeG~wgT~jVS~jVc~jVg~jVG~jVP~jVY~jVO~jVF~jVq~whX)) (q (a (a (a (a (a (a (jVR~wgF~jVl~jVr~jVT~jVJ) (v 3)) (v 4)) jVb) (v 7)) jVK) wiq)))) (b 99 (l (o (q (a (a (a (a (a (a (a (VO9~jVI~jVb) (v 0)) jVS) (v 7)) jVq) jVr) zQu) jVR)) (q (whp~jVN~jVO~jVj~jVl~jVF~jVK~jVc~zhT~jVU)))) (l (o (q (VO9~jVB~wlj~wtN~wkw~wi5~wiI~jVR~wiq)) (q (whp~jVD~woi~wur~wlU~wiD~wiA~jVU~whX)))))) (b 102 (b 101 (l (o (q (a (a (a (jVI~jVY) (v 5)) jVK) jVM)) (q (a (a (a (a zTe (v 4)) jVE) jVq) jVo)))) (l (o (q (VND~jVr)) (q (XcW~jVc))))) (b 103 (l (o (q (a (a (a (a (v 4) jVi) zJb) (v 1)) whr)) (q (jHq~jVh~zAd~jVe~wfR)))) jVmo)))))))
private theorem uCqg {c:Context} (h:known c (follow Fax.get 55 false)) : False :=
 Gap74.udq (d 79 (uA 0xaf405e) (d 80 (jU 4233992 0x78810447d99bf) (d 76 (d 84 wtR (d 83 znH (d 81 zeG (d 4 (d 86 (uYL 0x12f43a00411771e1443f554ddcd5) (d 87 zqN (d 74 (d 23 zae wvD) (uSD 0x137a2e83ca045ef0d1609cac6465fa9)))) (d 23 (uE1 0x3f18e0fc61a603c68fd1f1d12b8f000dcb6974879) (uCj 0xfc6383f186980f1a3f47c744ae3c8998ada5f14089)))))) (d 87 zqN (d 84 wtR (d 81 (uU 0x80a81048123104845d) (d 83 znH (d 4 (d 23 zae (d 74 wvD (uCS 0x2578470bcc288101614bd5e45542c9e15594ba479))) (d 23 (jU 7473812 0x7f38371fce38973c712fe8b83712657c81e635d29187a403) (uSR 0x27c460f8052038a3eaf415c711184d4b9247029)))))))))) h (by decide +kernel)
private theorem uCqh {c:Context} (h:known c (follow (follow Fax.get 55 true) 79 false)) : False :=
 Gap74.udq (uA 0xaf405e) h (by decide +kernel)
private theorem uCqi {c:Context} (h:known c (follow (follow (follow Fax.get 55 true) 79 true) 83 false)) : False :=
 Gap74.udq znH h (by decide +kernel)
private def wdv:=tree85 d (rL8 [zeG,zEA,wtR,zD7,zGN,zMZ,zva,zoL,zeR,zD4,zKc,zCZ,zCf,zzZ,zD2,zyZ,zL5,zGD,zqN,zNp,zOe,zF0,zEI,zEu,zMF,zEx] zeG).get (rL8 [((fun t=>jU (t%268435456) (t >>> 28))),(uFc),(uDS),(uQM),(uU9),(uBz),(uHr),(uH7),(uEZ),(uKw),(uHi),(uP8),(uY4),(uDq),(uMg),(uGE),(uV5),(uXK),(uMk),(uH5),(uE1),(uCG),(uBX),(uES),(uGH),(uBq),(uOX),(uET),(uQ3),(uEU),(uS5),(uKH),(uBx),(uHU),(uaF),(uEO),(uCr),(uFB),(uK),(uQv),(uFo),(uG1),(uAo),(uA4),(uJa),(uEj),(uDn),(uDT),(s 5 11 20),(uHy),(uSy),(uRI),(uAC),(uWX),(uPN),(uG2),(uAP),(uVG),(uCi),(uBV),(uCP),(uR9),(uDC),(uQ2),(s 4 6 21),(uJT),(s 4 10 19),(uOF),(uAu),(uD1),(uVY),(uDX),(uGp),(uMY),(uD5),(uYj),(uDL),(uOc),(uW),(uSQ),(uGm),(uGT),(uCH),(uU2),(uOC),(uMb),(uJU),(uNm),(uQX),(uJz),(uOj),(s 5 7 13),(uTG),(uaA),(s 3 10 32),(uSh),(uDF),(uS9),(uLl),(uCc),(uBB),(uH6),(uC6),(uRW),(uMc),(uBA),(uAZ),(uHW),(uWW),(uEY),(uAG),(uDa),(uRP),(uIo),(uK0),(uCo),(uGD),(uOf),(uLJ),(uAx),(uT3),(uCY),(uB4),(uVt),(uWU),(uC5),(uA5),(uBs),(uCC),(uD3),(uXw),(uLm),(uDY),(uLX),(uC8),(uFz),(uCX),(uBo),(uDt),(uF4),(uJk),(uFX),(uCA),(uEb),(uHg),(uJo),(uD2),(uLK),(uMM),(uQz),(uIp),(uEk),(uDp),(uVd),(uZe)] ((fun t=>jU (t%268435456) (t >>> 28)))).get ((fun t=>jU (t%268435456) (t >>> 28))) 7 5 8
private theorem uCqj {c:Context} (h:known c (follow (follow (follow (follow Fax.get 55 true) 79 true) 83 true) 23 false)) : False :=
 Gap74.udq (d 67 (d 81 zeG (d 56 zEA (d 86 (wdv 0x15140501038cfab0df2e066e05f77d987958580ab98a1893820c15033b6303117f722321f07731af0c78779e04f817869dec872a1c0af328448c949204c4f50225ff91490f01b840e0b0edf1e5e8e4f1c3ef7be0f8b0708ab8f0a6016c0f2f7125c8dd2282848cf87801d8de8f179c13c0fb7b40f4590825744c004e2e78a10c92642f0de66f8f2f11847e0f5ef3d07c58782125f494d35c23c96d090b89d48a1b8671c1666f8f2f709f83ef7bd07c5981095f414d3d40797b4245c436a4d051119e0ec038c6f478bce09e07dbda07a2c8412ba264dc5cf1421925485c17e3b844b1b9c03c0f0a6ec0ca0402095d1129e2724289e9264300ae44382c7e6313d626fcb8f35800a694cf42484e1004f627d3e17f0831f079fc1ed7f4f03f94b84faf80000672793c4e23439b98e074f90440015f11c23c40bd0bf11f821c5e0b9de0b9ae0b8cde8b03bc9ae0ef578040119a7e2a16229cac080297904430068e288a60fca1e2c9cb88faa15e09c0f8663e3b57a603e1023a2200180a250308b2c000950417c3d06e6f1f07c6995e0f7a9e8f200791f33fbd5fb0c4fa10be1602fbf05e05e0ba61cefe0f82f485023e5ca377f4a8927b10b007d53c07587a9d6273048079226284ce2b268f2559e4e4a5929d28b85a09e39b0b08eef85e2d2c2ccc0c6f831305e2c1ba2283305f158d57cf80548283b54e44203f296057a84eef6583a99e23f01043ac40c268442000e2fc178177c05d34bfa5e9123e5c4dc76efe95124f6215817bf05e05e0ba61cefe0f82f4891f2e22e3b77f4a8927b10b407ce479e7e2f8ee138b679386e79384eaf84f27a9e39a8728f5c78bc4997a55904a5d24932b6159e2e838c9118ae01c88d122f) (d 75 (d 82 zva (d 49 (wdv 0x545014045f8e2c1fe7a70178e8ff8ec0af32c1f100320af6e45ff907c86235efc7160ff3d380bc747fc760579960f80029057b722ffc84e4311ae10382dfe5c9c3fc787a3978f8b937fc6703434357f0c2e327377432e343379351421e8cf1fe0bde1fe0fc0fdc87c1f82f4dff1f0d34c14e3f03b17ccbf2c736d1050ec63ff2c987f1c3a32e3c5937f8cc0a142afc00e3666ed09714e2bc8662dc7058fe5930fe387465c78b26ff198142855f9c2624cdda12e284d8a2143617efe5930fe587465c78b26ff198142855f983626ed0971426c510a1a0b77f2c987f1c3a32e3c5937f8cc0a142afc90b666ed09714e28850cc57910e0b08bf1869968fe8f196000625c6004c8289e084829eaa5039e2d220e4fe7e6e23f06f3e4fe7e84f04f68f6644f4573fe18183fe0ebfe7de8e7e5fe98983fe5e644a13e117477ba267714e3e0e5c6ca1e30330706760eeec8c47a5c9c3ea13113bd33bca270a2210974b749fe09f5ff1f1fe7e6cf1f389cc7f93911709fc09f045d3783c8723becea76615e89feef278d8eab22808f4b03460026f09a0e660380000adeda0970e150a9b185084823017920981d1a21043954aabe24087e12f10f6af04f173f85dd5e4625f05f0577704020ee572bb5d0e49f477b9209072fab1082819c13403f01f97e79f0e7cefcb3170cb840864eb9716ccd88bae2c1a72850c7f838c0ce07e01cbf05e2cdc2c8d2fe978b2b020237271f07674bd911113cc4300fe8489d122b) (d 4 (wdv 0x5450111788c1f9a4058a3f7f08d2ae1c89d6ad9e4248304d0a05801c7f2c987f0c3a32e3c5937f8ccb93557e495b53765dd9aa254311ee44382c3818385f82716962e0697f4bc5838d810119b3ec0d2c889c409e1a0ef7894ba13f1fce3f019e368fd09e09f01d813e4041088ee64a45190c35227c4043f828660410111873a5ea7e13c139fc09de58f9fa6c13c684e4107b1c85d0f8176c2f9f2e27a286f8e59081921c120038bf05e2d2c8c1cefe78178b2b02026727674bd9111338389886237c89d1213) (d 20 (wdv 0x15140382dfe5c9c3fc787a3978f8b937fc6703434357f0e3e737b03232e343379351221e8cfff2e4e1fe5c3d1cbc7c5c9bfe3381a1a1abf841f19bba1971a19b8968c10ecafbfcb9387f8f0f472f1f1726ff8ce068686afe207ce6ee865c69c86f44087455c8872a85870637e09c0ba622e7874bfa5e912368d4e2e18a545c413c2f29f60d6da52ead2752ae6fe1d859fd481397091f80c8a12189a200cafd04c104311bef1304791b17c5cafe0be88e2e4b0badfd12c11c443ea232811c94906122aac48f2e420120884be250474791b17c5cafe0bea2052585d6fe89608e221f5119408e4a483091556247972100904425f12423871791a847c83c7a7384e8f07a5c0ff09be4c48f360724209c6b9143082ec9144c1344c9328c0d7b108a051fcf93e0773abea0381cd031850729fd240208402c4142686c3000e943ae05303269eced6361b3306ce876b41259ed4c46233190cad3fdbf9043627f898cc70af320d75a9342d48f7fa892881520407f9949e83e4c82bbe49db747fa43515f00c69894c48806137881ad29d258bee6e1f6221128844fe6e587338a144d662dc28b23d94fe28e53053454114978c0290a55d63edd0616b045b22c116376a0d0e483b22dee3f01a348ee7e61bfa55c8b8ed836be889c49ca73d3b36399f00149c200d8e7ea591612cc418c4d66da44dd433d94843923f797d858d7372e024ef1b5be2c442ca4c4ecbefcb3712422221a442f701414ed3b44043144445e229171272330d8ec660c0d106a4fb01826407887e14a50fc35b7289a20881bcdd38431a26a4b72dc0d3140dcded32c2ba2ff648380d0c08a01eb509091105117c0e20eb54a1372b7e0b7816e9f116e77010f2dfd29e96268db30c2b43cc35fdc9a00d1b000c047c5f211c7f9d1237) (wdv 0x1541d51417e1a7f9e1c9b817860c7bfe712f23c4df8622ccd0b3932056d8e21a9c722161cf9e04384f81b1d38f59fa3ef8204751c9b2204f931ebc9151023e88920e41bfc9040427c0c8e9c48549fa3e48f0408d29f9312bc91231f48510686fc72c1ae25b4a5d4c0a7e59d8dfc5a8d386ff853f47de2d49bc2d577fd1838a71237c441f63401f62449e47b0888a7e5a91109121119103e83ea8508cc6ddca5bcbecafbaa4a933ca93116e91829e3e3f83e0117a91a70860bf90d3a53e93f24b5fe4fdc77034bd11287f97fc9b4ab47c526ef1d82fd221d8d28e5133df669b28309b71a0849bae58d2bda79625a88e6bd3f7488889899d5050c841434f334fdb79efe24b14ce9853036dbfa3e487ba64a4148860522f88a36867c8ea4548533526a43086152022999f5229e7a7b3719ab8414ca281b8cfd4d9db40dcc37f9a58fffc8f49e84e3845c8b8bf82199717f9dfc17f17d2f95f4eff4b3bbe098131974f16af7c979fdf256010c209a724c158ab20a39a17138039d1351417e72c3fc2393e05e726ff8f825f8f24c10f8c05e041c6fa2ffa0fa1b0c71c16108bf02c0781cc28fe8f4100c44f191e451059e10609a160bc03915e63615b65664a29c67871962a7391b83131d3130336372804e5a64a61c68cc229aeaa6ca64849850b08801cbf3d55bc07eb3e5c1c85e1c47f73e50fdd3c7c7cbcc523c7d9c7f5d9fc8443d31f401c0c0130a129c0380504a0543b826cca1540188340324811875221b9875ce3964b3c6586183de3ae53678e0f4748472be3ae8f0411a990cc0391c9fd7fce1e59e7c3cfc7d73cd9abbf0690d2cc0fcb93a1397572f3ebe4d29a6f8845fccbed5e9ee4f3977cf6f000e5eeaf2ef72797d084ef42b2ef9d070f0d038708404494b044470102881016f5a7449f81e03c0e6147f47a080622380cf229dc182684c2a00e247e5c7983e3f03dcaf07d05f1f165430ddb98d0b4282ce3b))))) (wdv 0x17581614151444a223206761102116a2151e02c9dea2828b10e4c0b1d13c9dc6fe2de15e27abb7d3530570df28291de92526626f071f52893138789bf21fc7c77dbe0f47b3f3eb2c33823cb13c6da65b7c5279e42d4ce1c98f1141303955328219e28e79e9f8108a10a5f08bc14e7a248f0ef8f34e891c1d46ae47bb053b6502891e0248f8fb0d98cbee7b439451948a360931312bad7fb535b425832d2bcb4c460a46b595c88f62c4ea7b40ad278b3e7e383f03d69abf59619801a8e1a4269a3842f84e91ed839c91f4f365f841a58bfc47e20cf5c106bdff13e16773f49a4524b458f1c0a753e47a641f6a050f8988fd4cdae1c1610f5ce3e9e45792fc17efbc3c9cbf833823d0ce1373f0303fecce7c53cf213cb9fc2f931f190a2921a14803bc0409f8fe71f80cf1b47e84f04f80ec09f20208418077325228c861a913e2021fc143090088c39c4fc7f38fc0678da3f427827c07604f9010420803b9929146430d489f1010fe0a184804461cf7ddcbf17eefcb617bcb11ce410ee2b8ae6b9f6d90a499860e414281b0079b244d4640e504562163f3e7509fbf9afeb4a3973c0d8e009c185605de54702b34230c51baccf711c279aa00391e521c6b82608958820410985001c58732156d68c13f2d2d27f59a829d18015900a4a1a5b232217ea4a9e4643945fcbaf9f0ffbbf4c38b02ec003687d34e2cd8b560d8104fe217a27b0cc2630ed249f13dfbae91d7ccc7f304f33099bd3d24d04959aa54f210729a940f4039ea95278bca72bd21abe1a39bf806b20149c349609d1918733031323a087487e0d47a0d825208da0ca02aca214180504a351ca0298ac9c42f42f7941185a3712bc3a852f24f95a418d690a9c210a0f621c22c2161e07b8176f591f23e3cbc79f90f4d09d0bc81f51248bb10b3f58fcdaa227071121e10c03b46950a8cac925e57962418f90224bd7a6549d9f20001544e79bca8c95aa55598f940817839091089e01c8a26928544558924d345169585455f442040e64cc1a811380200650fba380bf7508214c23fa8430a8e92408818850140611888632ccf03d0e261ff291ea1c8132d90883288de320bc6f423a30930c0672258c87d294441c8a854309a91c3cb361bb134fba61018427932bb13c203102510405b83c7be089a894224b40118d82a04ab0ab0c300026b32a7aac99c64b1ea125182ed9aa22a08024381d0074dcdcabb51111277a7e4eae4bbcbd9d15084eb8a7881f3100c63177d0871f3f08de2f3f084479c89e840fef19b98d3e71f9c9a8d38fc2446009ece20884c77e809b9b95769644449de9f93ab92ef2f67454223af3cc80a0bce043484c610b79c2869e46b500a5f221733b242181cf125f))))) (d 93 (d 81 zeG (d 88 (d 56 zEA (d 74 (d 90 (d 85 (uSQ 0x28fb1cc4f83b79fab2ac9f4785b05) (d 20 (wdv 0xe52570b55a862a008dcde7c3f8579c7c2c1e79e0f043efc7fe4fd0d06843dbae297c746b229feb6281486b86836c43cc10a3119d15c03c8d9a7af0871ad2b0fcfe112148918220819b0000901211135028a883900cd07c01de03b18898df1a9779cd9b1ce59964ecd97e78bdbb2a48eb4a1cf91be6b4da50a55c3f552a80c6a09ebe83909108a201c208b2a04a90d0e01191a04a448984ca91c4050485889042860e4d3b7a6f0a262859c3da79513b074664da5b23012c4512e208124381b80712be1e7c3f19eefd3170a229918f87a4c05389da8f469308c7d0cd7ff4842701700c6300cfc23860ca409d6219084038a40389e2614627998221042781e20ea749d9058a0a0bdef25889eba6e9939112e048bbb3f22442f4636403444ee818490e05a01f0320975f32705786c6f1f61865f40ee63f0004c2c32f1e86e42e5de1045994df24ee08b4ed51f8140822af3b9d49920448bab1f618d17536458c195468cd92b221ae7666ba9d1a58b359ce5d73e4290282ef82e134e801d084f1041121d0d803889d9cdc1ae13bef7c27078311cc469d2006e2e4463a88204d0d06801deab52fa2b4ef02b464523a04010104670ec0c26a5c2a00ed9052c3aa921448329054820badf5a1c458cc65ae5d1fb7277977c762f3039d8ed397e9ce38e9f66225fb789d3e421e47c77a6bab88447b512895e0bf5c874565af9067e7c4bcbd349858f2c161677b1c5c7966c3b95682920e5cd4db953e95d82c25ab1589b0d975ca272cf338a8c4bf843abc5309ed24ea1af5eaa3264eb1b5284a0f5bad5a943983127993250a5cad12563e71fc3dbe26f2e00e6697cbc64424650f4844afef258f778cdcc64f9c61e20df4b05c413e41e56f8c4599dbe93f073799451f85041cafe73d2ca48c42278b8cf2e8d9ccc33534d38ba1eaaf12e929e279084f8e339cacd431c96d9a870d3313a25c90bb93f28640859c8913f110953e78e89609a6ae8fc0e218d0b6cc9000e18842f84ca7de0cae2639289fba854252c8cf20104350b80c268602a00eb728225ebb59b35751e5af1defa3905c0ca5acc017a8435306a2972020602120a1b903f52f2f5dacd9aba8f2d78ef7d1c82e0472d6600bd421a983514b901030109050dc81fa971bfc3bff1df1dc1bf5dc3ba973166e386fc9d2587dcbb8e8e10dddd0baaf4580391612c27bb1131478992647a3ae4ba77e54f303d0a239189f0a0a04278e02650e47) (wdv 0x148382d56a2dab822829e67351fa0cb89178241f37c1f0147d917bf17791cc510a3a0a7835201fc022e41ce60180420b3cd11505315028f030c68746400ec4f045985fae2c2f04757f3662f160a047b7f402402b2a36902a3c5c60163cb6c47b6cf0820b6f0ebcbec6eae1880e42e05be3b0ec75fbebbcea101c610711092fd3aedc10881d62310ca656790601a1d12c03e4125b8156030ee779468600ed0d9b60d829f604a9426d9e03b852bfba0cdedbfa5c884d9e018d312989100c26f5a84848c89af0306820935f99a7edbcf7f0a78a674c2981b6dfd1f243dd32520a44302917c451b423e57522a4299a935218430a90114ccfde4b3dc683a4dc29a4b1dc44e3e14e90654e624752a4fb53b2996b829a592c885d55a5c62aa78f11993e3a341c3c340d6255fc040a120834d5d69c0ad7d905c6646c26823c409f8dc63cc70933cc2b5e1125c303ccf9bcc77de798be888d3c8afae158604698bb9b02605de01770e6d14e22e89312053da35e84480bb2653c3a68f2cf7229fbfde05bf53f88bc533a614c187cfb63bc0bb8de250d49117445d4c622f08bd77c2a5149a93f3ce45167e1c5fa728bf35f2c7d8b665e179f6941189691b28c797c6f5d9352a2c7a8f5101bd5d12e3223b37bccc136fd0436b80e2a93313134440a038da4d04be713402050372b98428220d8b0e362ce8411d9788399bd29a4b1dc44e3e14e90654e62472127da9d94cf40a6964b252aeaad2e31553c788cc9d6cfba891244299e81cc7df0aeeadb319eb0ee63f19ff5c0f496afd0bb362b81f49a595d9b38b3666ef66c99420448644a00e2b85e459bbe2ab871ca63e98a67eabcad731ac941e996b2bc3b361d6b7eeca626987a64e2431778258b73f39f4b671c3cde0f09a7c8514cb91aa4aa03480b09ecc0f6d00808dfec44eb11187c42052481818804a8a4a8884c804183a43e4a912f3d0f0cba5f1d1167968548c1a9f13300a2152013807323b))) (d 94 (wdv 0xa81ca00e22a4f6f4427c7066c180dd9fd448b3a548e46054b8b9ed42ac10c5d3842fdb9cfd0c39e09e0e6703813ef3d1c62735844564778e01697391fa1d289154880e7dd45dcfbe70c19b0604f79ebb3a022688207c4ac65eced1f0621145643871eb488584725fcb0ef8485cee173fefd2f998dc1008423bf7a0c5e586180d2e531504d3c9e44325e1d948fdf539dc2e4ff81fc6cc61b0b85d5ffa37bd80804cf27b3d1e423cbaec84422783d562125033a270077eadc5df93f163d18b0f7275e5ab00004dcb970ecf681013990c9cbad1a1d714011ff710c003c18d67408226120b8072875e73efbc3066c1813def9e1187162481f125156a785fa14b91290d5c78ea2ee7df38a0cd83027bcf3c101a18688207c4a465c9e142e0c588a4872d1ca07c45fb1fefe7f827e3f3fc3f55c67f92cd307c05f83c660998f4711e0f4016f43d6653c0f511e44e70e8f016c68864aa63240a1c420bb7f5afd797db3f37d3424f8f54987a332b847d2e686ae90adbbad1221) (wdv 0x382d71515c514011e73f561df02b0e6e0e04fbdf7fe08f02a27629c3e6371c2c28ce0e22fe274272203cff39fab0ef973707027defff01b81513b1431f11a95033f650511511101613a1e9082019c120038fe4624789b59e05f023b11c08f5e36793afc103309a0c42663401822a34fa2166534f12c8930bc9cbbfe2293f8b775038f1c0e276eaf9b805766753ae4b9e140b9b31dba4527b1c93ed769cf544c84f244a0c5242640a10808a1231310a0a789108c844eff32a323ec72f60faf32c264d4ed17b0d411371413a741864c402c00f48516c1141e3cfc6a59df48e3b8e13d7df7f847096273892a1f882c8a3ba628a9a2728d4610414342300753eb836be1dca5794674c118170eeb2bd01286421519bb264604178bb546ddc843fa3411a0fd01f9cff57877f1483e6f83e04fef7f7ff85e03a89f63b7e43ad49e3ac832048c2bc0e245c8903fd00c89d5224af2259ed884cbc8acc8b60567f32f45739a86c40148910630a444149e9c5ac2025014ff6304e0dc845b82ea6804f5d3e7cfd1062be0ac71ee1c13d7afc76057927c4fb4789f1445688f23cfe349fa11ce71420848745100e478f1f82ba8b8178b330b0702bd8ba3913339598bc18b99cae980d18989e2f21fc0f3226d8a25889ea05efc5c497d27a6c7c797b205e24bd92fb02f9d1be7db7e0687df9f175175175255e8454f360d4fbf9245241249ccee862490d0ce01ea283e3bf1fbc1e6b381e5f79bd06e2ce8625e42280e4462bcc28263d9e8c1bc115ec08a0cda34923b929922a69d068465bb45a0456d368fc6222bff6caca6c7f73732c707f78264cb25db30ee905193100a80389a8a0267fdaa5ee7f47860e08f09a2604fdc1dfbe07808500f65d936b381e2faf69f0036901409e739135fbb1115c0c28a291bb537be11414b1b052f1efa44c4a494bc3832fe57c7e53fc54874fbc88f9a5320a292f48f5a899222710c0dad60947d18c43cd5b96cc41b666b389fa24427ce347d928628a7f4453344f47f462462e9d0f65a8ec665231d91a19bdfda8a1bdf8bc29cd8fd8d97698be0a13e3231d914cd969d869b14d76a73173232713d111eb89525171415011e73f561df2e6e0e04fbdf7fe03702a2762863e10142a067ec60622fe2742b21f3cf543dcfac3bce78604f7bdfe03e044044a22421e474c1187e8211fc450e90eccb89bf90e235efe1bc0cd8d67ac35aaf186f25d0380cf8342f01e20710e64937b0c4be8695e33ef1131e3a0c52426420808a123090808108888a78f044efea2809f53ee7e8c2be5cdc1c09f6bf1c8e04bc49e89eb4dc7c200f2245ccbf9c1c7c353d9cce44876f9aedda7d760b7188066180609a1e2b723a39c760016839966599fb6f2c67e819a68cedb2243af124b))) (d 17 (d 4 (uSy 0x16f17e28be16d2d85f29fadb570862bf0d5840821655480199a0f7008bf9cd52a9) (uC8 0x1fd3fa7f8faf8fa7f8fd939f938a3091838411808f7a18f08093fb38a91)) zD4))) (wdv 0x2a28021c0a17f1e2e0ff830f4f017c7a3ff1fc0d7ccd0443f10017a13d608c089bff907a424868644500e382c3f8e3c1fc30e9c07c747f8fc09126bd07c2013d584c112a48b321d21bc671f8c707e30d301e347f1f00825741e00996c8508648790b637bf18e0fc21a603c68fe3e0104ae83c00374d90a27a43c85b17eeb8142fe3c5c1ff061e9e02f8f47fe3f81af99a0887e0004f427ac1181137ff21348490d0c88a01c70587f1c783f861d380f8e8ff1f81224d7a0f80037ab098225491664424378cefc6383f186980f1a3f8f80412ba0f2272d90a10c91121645f1f8c707e10d301e347f1f00825741e48e9b2144f48890b22bd922942ac42ce8c586f1c3a7160d37d3efa94e60c904f6bd408476015c4f1c6ad2664c619a349e931284e1a03c9d33a040a3d26cfccbea17618c4710fe91046044a534b72840920612f21c00861f8d1221))) (wdv 0x2aa883822a2838faf37dc6f38df17de3d8e56cad804e7e9b758a48842b9af950bd381d0530a666a6481425054145e9e82404442144cf161c293f8fc217672fc5f478f84a78d9ea11f916c655170aa63d2f9e102cb0ebcb88f3812be14fa8d0b828914784e01c71e147839032a80802010820124451e221191c2297ec4833f4f3f330ef13e1c9c2784f04e07de0c27e49c1f964d91e35e57c5887c29de220cb783bf4fbfcc1df13f7c748c13e13e2309fb380e39ca729da741d4f57388e3cd53110657a7ded761b0a1cd96c4e6700857c886027a87039114705601c4d45019d70dcb06ef977341a95218c84fa7ae48a084929f289dc7be31e1bc3366de58078e8581909fa7e244041848a482f00e382d3ef6bb0d850e6cb6273380435e60271b059e056122582c60e445261b007781f9ebd17e6e74b978b8bb0f1095f1977e0b170610a8f0b0038dfdf9df8e7fe1df39d3cba6b03be0ef8d6123dac058ddcbbb7742eabd5d612c6ee1dc5d8851cd0b8a001ef7ce79e1c25ce5c4d9c095f0a7d463dc1448a3c2700e26a05a8328e619b7940111c17d1efeac2fe3d8bf6fec5e0befd48e1448fb045e1c6470fc45f0f818aa42f220c9f58791dfd183f876f57f6e1e6eb60236c82e002228662e87404512810de4b8e3161635b357833546cae232bcb1b11bafa019a7f4771a30248432e44887ab986d23df267be0eeb3db23db19fef3ebc9dd4ba6b1162fd29db3ab9793939191a9ab58cb1bc4419f34385c65c59383b73739e5a3a6023c5d5553f6e45e15487ba5c2f1f37dfecfa5c2f9045729bf90b31ae579047e926008990cc37ac0f6ffc78c645f9a4c5f640f6e40d27a828ac8a22cd88994887f88bb1c8808fa9287fcb888951fe6ad120467df5f25a7a7468b6f59b0a60915806e96407c4278ee3d))) h (by decide +kernel)
private def wfZ:=tree85 d (rL8 [zeG,wtR,zGN,zD4,zF4,zF9,zKA,zTE,zyZ,zJo,zMi,zSA,zGD,zL5,zNT,zqN,zOU,zva,zCZ,zF3,zMH,qeW,zVr,zXx,zNp,zK7,zMF,zGK,zEx] zeG).get (rL8 [(uBc),(uF4),(uU9),(uBE),((fun t=>jU (t%268435456) (t >>> 28))),(uL6),(uPm),(uHs),(uAV),(uNx),(uSE),(uGk),(uU2),(uIX),(uDP),(uBo),(uHt),(s 5 7 15),(uE3),(uLI),(uBJ),(uZI),(uIu),(uDL),(uD6),(uFX),(uGv),(uSx),(uDN),(uFY),(uQ0),(s 4 12 22),(uM5),(uCZ),(uMM),(uGW),(uDO),(uEP),(uBz),(uDs),(uSj),(uC0),(uG8),(uHh),(uDp),(uLR),(uCr),(uZx),(uOL),(uIm),(uS2),(uLJ),(uGR),(uDv),(uKG),(uKv),(uJK),(uAX),(uC6),(uMa),(uLB),(uFG),(uHk),(uDY),(uDq),(uJk),(uAv),(uD5),(uBK),(uBA),(uCz),(uXX),(uA9),(uEZ),(uE9),(uA5),(uNR),(uRm),(uEY),(uIM),(uRj),(uJd),(uHz),(uP2),(uSk),(uH6),(uG7),(uCI),(uKD),(uLA),(uLL),(uN5),(uDC),(uDn),(uPH),(uDt),(uGb),(uI4),(uC5),(uTm),(uCJ),(uMR),(uCY),(uJ2),(uGp),(uVR),(uAn),(uIO),(uEI),(uSI),(uFz),(uMq),(s 3 14 31),(uJu),(uHH),(uIk),(uS7),(uAo),(uJG),(uES),(uDk),(uMj),(uJ3),(uTl),(uCk),(uPA),(uTh),(uGo),(uMP),(uN2),(uJn),(uK0),(uIr),(uAd)] (uBc)).get (uBc) 7 5 8
private theorem uCqk {c:Context} (h:known c (follow (follow (follow (follow Fax.get 55 true) 79 true) 83 true) 23 true)) : False :=
 Gap74.udq (d 93 (d 81 zeG (d 102 (wfZ 0x2a25859c08a506a1a0283a38b46e8d7e310e48b066cd8b2f0f1932689123b27e6499124e45c9127f21c8473257208a506a17534da68e989671d095d5d0d464a4b38f755ba4c9509eebf4106012940e4138eb09b4d1a312ce3a12baba9c949499d873ab2f0efac830094906609dc08a506a1a0283a382c8dc8d7e310e78b066cd8b17878c99344888ec4fc9a190b92227f21b83f32568084688d7810988063082f0c108a21e747e41444c4c2904e46808a8ef1fb208422fb36043f1278fc41b06e51eeec4041016f0c572049f1fc20d82f22941a382c3cfd98f99efd63d83c780223ee86b38a0a86260c21428168276278ca13c23e1c5e87e2fe11e08e9891c0bf5fea3d91c2047d07ef987d7423ce3cc8e91227b10819a9b134139ff875fc46298da04f83fd5604f98caf9827ec9f0b82e6c819ecaf6f1fa4f0083c21e31a93e9725c9e888a807df5cf0f359c7cf26f879ac000fc8f483ec9f387e8413a42d02e3c3f1867867efe8f1960006a0f69e492c8a790427a21580f1255a02008421210928a8325168a20d8070a39) (d 74 (d 68 (d 96 (d 56 (wfZ 0x4b53d7ab19b98c9f389e769cc92f54d283c17e82a04bde4c3d210889bd38be8662444e6741f0ae14d533e258dca6823aef724bfb019a2b2af842309e07) (d 86 (wfZ 0xa8226e3c6db153aef495271e88a3307bf59af6332a60ca3144a286231499ca466e89070121911c13d0140d4947d1cef48c772fc476fc3fbde472dd727f4a31cc55458bf3f23d2f248781dc7058db17b79c33c357cd02191c1105e5681474f14213de410468643204fb62f583ce19e1abe68108fa3ceda78a109ef21286fdb17b79c33c357cd02191c1105e5e81074f1467790a433a50a0d) (wfZ 0x86b0962242ef3bb673fb19396eca39e11e8ae47c4ed1a4ad892ded144b7ad451e3112a69edfbba22157a8a02872382c2fbdf87d2e3f5a3eb1c273e87f23610469e3ac48d3a9359726905c209d9a1e14f27bdf87d2e3f745dc0f0f9f87f26c4234f1745c7d2e8f73f90b884ebd0e4a3ebbdf91d563f751dc0f279e7c7f0f6c4239f454e5b153ae5d27d0b8935a3b687c4fc884a1fa90c1694d0465b6e6a382481a3446557f042726e9428b5e545004316bcdfbde7fd77a397ac08b6a40015122c7ed1e4a88564bf16bcdfbde7fd77a397ac08b6a68a89163f68f25842924e384f1904e8d0c81b24450934e9c919620f11fca5b9e984b09e32cec786240af1c0c3850e74eb11105102150c413856a39495011413e37c906ef9777c199422068d3a8fa28210917220e17542fbc2a3a087959b416030aac3edcd601008948a201a801b06c15b3156412090804b0112487a9ca37621802030f005ccbe7331a06c31289586ac062058c4b10c483bb3c01a008303b4086c018e00e1042b611da3b09d99eb9a820b0e11131e81a8de88843fc2dae149ee42420c3454a04818518603809c21767ffb2eedff3340d20d5eeae45d9b8df21cc3161e7c111803250c9fe43a1ee593f7facdbbf6340d40ef34b2592b19f41ed9c6c0d2782ca0d7b20e035281e027a828b2c8a062382c591eae91eb94e041192bdd1052e8a8f4927e2128ef3179fdef54715315c01370813f10411b0d08813d91eae91eb94e041192bdd104ff929f4cf884639c22806be7edfdf87d7f8e3f11cd40db806953f1454480132442d1be441c82cdafb0c3c22966418e58b79b3244f104e2058b64ad1c00562198d731cd5fc059161f9cd0c45d7f47bcd24f3f16f1db5d1c01510c0679e11ce6615741f02752da363a2ceb773550252251a988a62d8aa8089aaab38454888431e596d065df6425acca0d358ea0a213212487e0c2088108f88542fd79f596ac1885e9592c562c5bdb73ba2a8a5c7a20619411ea050c843616e75ad7d65fe148467a4fa2caa528c51be93a97a2138afa0081c167f1962fd69b03e35c717ef0d71f020aaed22c124a3cb6da0b841baa9071919f0fc13abe59b0ffb69d815cb4138138ffa1392b86e1225ebda33a1cd933e6dbb44b9226fd04e84908cf89a09efe1c9c4fe9d33817c3af8f89fdf87ae478141535ce9e8a7bcd89db3a0ae40240014e686424a467c4f04e4497af817df16bdf7c59ab10626197c4c5a2eb0052140a75fb9f9343017832f0f09f9f0751f934b31130117360117191351015367b2610f84f8e0b654cf8488d259b063974de4083012a036382d99050413e085e25c883a598860684bd312482ad72147041a11ea44aeb39192b1765d1c48edddf37573348846505c5d8d5d40011fc43510eab59e8d0c65a31a0d31de40823934928a142d3c2867a21687f0a5d))) (d 56 (wfZ 0xaea0a80891a9f90f8843d08c5df47845d2bcc52f52d51094b3c10a4ef388e2b109c235ae8ea5fb0267abc21015f7a09) (d 87 zqN (d 98 (d 99 (wfZ 0x1514010e59cde5991850241e10208146160d827281bbc7bcf39e1813dcf5987a0d113790788c8d74f8554fc4d0890ccc78e0b75f657ef7cf3e1c0deefae6c89121b7c4bc71224e4f4712753ca922c368d487a65cdddbdc79cf0c07ec7ad82083de22e331723e35d3c50860f43e43331fddefdef9e7c381bddf5cd9122436f8978e64e51475e9e54a78da3521b9871c167ad2fbf43cadbe73d209b10f1b67a89afc5884f09cbf841b45d2be3c224c63a5c8f0ae325d9780044e8b79e5a7e8e10c4e06803dcab77f00430e469c65b0017913b9ee8300c446bd84e11b1007c1009e023ac2782cc46a8c4492ee775bf12e3035c3754097c0db1f64e449b9219928560d426c43851cb3021d16f0a13) (wfZ 0x521454500bbded62a2f0c99f9a43e150aa64d9761bc1cc8ac448c01046048e87ed526091084447d889093c705899a5fa6ea3ef8f698178928adbb171f771172d32f5b797eade88a45a05a6c8a7c544d25c1e4cbe76288a5c5a8ba9c24431248706704e45fc2f4fe37f93c3f4fcdf53cb4e13d3f5f7e679d30b4ee607939ee4dc9f97f995bf722224746a752a3274fbc022b1bb8b0cc7ce333797dde9d7e840fa31138e3c436992ae113e5c14e291290fa3d27a67479e3d9cc58a9f0fc438faf10e59cbd4fc9eafc9182122e05cd909f040380855939cf4425c5dd8aa8fc28b0e5054041a31b3f1287e031e8c0f126fe710a563c90bc5c17106c8a2cc8648dcd1c5a7edf9cf0c07d7f3c20b34704c791f86c854405b21e43019e163ad7a31f9f67c4edf1e253cd82273bad6a3468cc9ab752378cb9a34e643a45f41501074769fc3261fc30e3cc38f064dfe3302852abf384d7da12e29dc88c21c047ce1f6d23eafc270bf45cf605c2f393bf9d246d11b10f2f4dc8bd0e9174ccc50f113cd0af556b7465f9f395c786de3fe1799c0c4fc3ab4ea2d166cb458f54b2434ea92fe2cb96ccd224a1fbc0e1ca8a0083abf391f2fc1f05cf605c2f393bf9d24b97274cbd173b3e917490fe78e8fd0f50b9cafc711f17e04c0bb602e0bc74bf9e891752785ebaa6e4978c0edc8fc87483c896b2046ce124665324232e6b64c20d3f95d1d54fc73842c40f7abd3e8c8f3e7378a7d8c7d6233397a7ebcb880f22232c9ae8756b923e111e84420f3c9e3e32261ff0b51401093f182183f086980f1a3f9e104ae83c890a8d90a12c9152179f792bf8f050138bf917b701782f8f4bfcf5252f351278532f9368f5f6f2555256f24291104f9c13ebef9d00187e12a95ce705c6859553ea290a8f721e4fa8a878d042a8a440084b0ac7888947bc2d450040e238cb6bf4028bf6c7d8b05ebdfc7a0912b565e7e0f63e5ea822e48cd92ac3887c11c8a392bf480a2fd58f5858b97bf8ea048496aee3e03ce7ee4a045c4886ec541c4403ce39d18fd7e73c5f840b9ec0b85e7277f3a4972ec997c68d8fc8bf3071fc73d17a1f1df57bf30843f72781e64dfce2129d03d87aa362e0b8b0ac654450c89f8e11689c73e4cd979eea1db069c5972f0f79bb204d19381ee3cd3b92f8001b4081787e75cebae8c7cfe788f78fe39e5e3ee9a0190ddb7647e09a0827643139e257abd49a322f3f4cb98d0762c7f188b3a65f41eaf41e889111b334663d5d11ab57259f1117330204f827a37722d1c70a1d415010393cefe1e3f0798fc607aefe710b2e5cf40fb49cfa5017108984e1ee0ba1c9bf379dfdc3f3863d863977f384132e5cf23a689c7c9201705cd86e2ef05d0e8a78e57cf0fc3cfe21f843c10e7e6043843c3c9c3f9d0482ec7b64ab8da3c10fbb47a73d205f02f8c1562b5da30e8ae6ddf3dfb7e058cf0c07d7f3c20b3c4b8cc792e3513c5170cb22e43219e14708915d17d7425c551c19930c52d55d99922655a3e48fd8a568e6419bc43735fb579343eb4c93e44e11e463eb1194cbc4f5e5c407911197e7a61753a4cfae534223d0884443843ae43a299a716af431d7611b8a48f0731787165a4af51216112081263f266707162151518818df1110cfc98a53)) (wfZ 0x2f282a0a1e664f9fbbf9f3f0f023dbfb72b1f0343231d35031b0c0108913131f171f9a5c4e44252e382d8a8e254773c019e180fb3da686010d18088b08094982a24284278d20c2343c1f027c5478a3b9e20cf0c07d9ed34300868c004584220c151214213c690611a1e0f01398a8f14773c019e180fb3da686010d18008b080d41a2a2428ce3486aa3c2910e0b09fb0e3685b30c5bac3e8297c0d0d262ca348d65a5f40c867de903606c5b13610e8e7027187306404458ee923646d3c088c2a1ce63c592a4e9b863e698a273ad47db0d4cd2f39e0ab28f6a050144ea3a45a7823cf92642824411c65daa1485274245c4ff7e78e662b1b1767ec446967dd478bd353b17b3f0686785ad41c0e2b2588e8ea171718868122ed7d51cccb22b1b731347b3b1b087817811b50119b587a1221b11c731f6507333100101f5138177511053b8754110e0b097e795f9f73f3cefc466bc2b8f56f15c71a7af36ae02004183506499d4f256421690393820933d5ead5d042084ca6329ae9128cc9be5fb2bf773f3e77e5782b9ab78570e34faf657008008183283128b29e23298007270a2d57abab90410413298653a91245f4cf7eff37fe7b3f1f03ccdf078469ef9ce4780401086418fa60a40041ce89f573c82540c2074c122625f9ecfdf7cfb79e0e6be1c393fcf89d1cdc809a681bc375eaf0007eee1dead90f52b85921d))))) (d 56 (wfZ 0xa0aea80813e2307c02901c51f4fa8ae391c0c26a5c4490954fc10af69788e2b109c235ae8ea5f98812004d57842253e09) (d 87 zqN (d 4 (d 103 zF3 (d 96 (wfZ 0xa896285a382c69fde337118f4be72620da7094b934aa7c85c4275a152ef24fbc58cdcc69f393106c2b031d065f10b883600ad041121a0c4139a7f78cdc463d2f9c988369c252e54944f90b8cd6852bbe1b1280a0bc9c24dfbe8309fb87575b95c11e13e7fa3878d2681153ce6b453ca12fd29dcc7a05df22bf1c0e4e94525ce382ce4e92f7cb3aaeb4cb1c71e4caf1268840dd3d11992e9168f45d905c206c824da202df5c9ccfd7b9c7a87ab432b170f1fb10f864d244846e676ae9c48edc9c7a4bbc88b8908da4249351356bdf1c6aefe787f27637cd9339b02f0fed3c6faf4312226717f4e320cb894566a5649493e42469c89ab3c5888704c65db3a4b99d83d0868fa73a87e114041464dfe3da325e2289b209a43929ed1257ab581e8195a1356803f032602051ec84760e4262217027a28b1885908ba4838082c902d694404a808302122c7a0221cfaf77864c77e32a87e293efc63cc0fdf21e4a8d13c349c0d1323a47ac9390f95f8f36c77bf9b350fe9d23a70f0ae7c43fc83e7568f7c9923bf313e72d2677ec687eadc8af0c7f933cfca59aed871f60c797d75c79f86ad5cf9e647903f657c93b7f843d08f447280a1c8b7cb7e3dfba4e07984e30de4e2620bc22d122438fa140b88271a866a9ea910b202fbe788f18ce624638098e8f1960008f9fe608dae4109e88627dc70fa9d1de7711bc3fe667b098dd5ffa278994c08044713dffd4ecf5991088c7038cc44555f44a281c8b81b9796990f61e03cc05e69d1f5185a3604e369566708384d4c06a09e81f2dfd87ee9381e6518c379389882f08b46890c3e8502e198d43254e50553cd8631634063c3c6bc40410da120a1c0c34520158270a35) (wfZ 0x515140ee5dde9857cf3e1c0776bf82643e09b5a886885d24c47a2d1001447a21033532200271c16c06d51f3050d2731631034d347a040083043f19e21421840bcfb9811ba3e708f1d4e64c632f5a3d020041831c7149e350a10c2064cbcb03691e6106921d8901c804cd347a080c1300cf229dc18268603304e17187282a05bf95f7f6fe43da01e07cc113fcf496c43c663e46668e92a929e3a43531f5428b3023ad09e31b9ee6c4edf1e293cb84273bad6a346ccc28f3267d48de32e68d787ec9cb020eb721ef1c7bbac730cee443b26e0439ad73badcb32409025cd725cab06ccb1acfdb129e905409065d05663f41507f15f7f541fcf321c07d527f9e48b31e0cc7c90c28e48a9671d21a3170bb02dd35b46239e7561bf1e229f271c051f61d3421c747367471e9272b4e9223c72e7762330f1c16a0a87df77bf7be79f0e06f77d736448953e25e39939351ccaf95245a91690e1078567815e85fc79af1b3ce6645c6617b6cf22fd98f4613047a16091dea62fd6a67600b4d05b0d44043c87114d83d4500f7bbb7b8f39e180fd8f5b0416788b8cc5c8d8dfc5086c86c86263c7c14ddfe23723af1e2b3863178ebc78be29203c1228561e1db27c9004d246c26420648784804e16a2836f77bef79cf0c0dddeb34821b12e33264d8da4714672642e5fe21e091d1dfad22de465b0c78a790c230b4bc65b1c78cfc411936649258892d578754b53ad46408266599622b2f70a2b))) (d 97 (wfZ 0x8616a81cb422c8a7eabb3b276513e7709667425828f2b48d7b7e7f2c3f87f5364ed5b2c3356af2cbf97f6da3b418e9141dbd00ab3619f7f4a3ca0a3a4c22fe7a47f02c94fd4151488d8888c0a95c4adbd487aebec549584b4ec4bc799c3c0c1b5f34445a2cb004054cb4fed5c492d7084853e443f74e4fcee0a969616166e9e6e567f3c28af0aca702fca76410abc5af90905521db9f285d9bf4e4f7310399c0e0743a1cfae423f0fac3c045e5843f9c0d24a14ad0fe4fe02bf24b92bcf135cb8ff39ef858dfd5a585859fa39fbc0bc11116c9c8fc45d7a19cf8cccaacfa19c93c1140fe1152ac99678a4e3ed0a0de18de556006c44d113404d006c0108086156111042d804d118a062da6804d40074940006e8116f106c21354d001b686dd4005000e7446d70e47f46bf84668866998661181e5fa4e88f06086082b5d668f1a304a3e46462e811946a8f28f11f22737f3d1cf27d3bed054faa628928f8ed00413d008dbb8562221ca0fc3bf9cd0c3051fd87b175ac23e21c26945c8780f400ba8028200f90711a9c0f813875dbca879d0cf2b8647e179313b0440a195bcd23b88080428000a0dcf8348a5b2b121109804c1082819e1341385923dbe318521091ced623000ce5f0e927959144aab2b0b216b6f1f97cd0c3048e7bcb585f10ae2695727b0053c6800a080f90c1b39154500dce791285b0ec5187df9fa7043e81798766f43efd8bdb2b55f55189b989a220e26b5f52a323731dafd5520a51cf4c8bcd7d263fc28b74999d83030a5ddae06469c05288496821c434da94d682978bc43c6ae1773cf233771472fb3830fb0dc07737b45eeef4bed51c77389b1bfe26dafd6a396e6078ddd5f78fb45305347f4e429068706104f51405026fce84f703f20a7798029c0abc3e903f613745804dc05bc286ca09bc021d2836aae168c621df21376781e570b28c932b38ce025721863442388271c1613cd59efdc9e07a84210ecfc28488105c989c252934c48a25f0b884e5d0e9a7bf3af6fce980f39bf79e210a3d69a38f39f8a109e5c856d1d7cd39efdc9e07a84630dcfc68598105cb89c2637189345be17199743737e44382c748798eb69ec25b8f84de7985e0186c4380e3f8d27c56578180629e563ea6a8b821a6cb79184630020054212603422e8270ebaf5ddf2bc331fc2f3319da1181619ade748f7180a028a2008a26e9fe2698a6d9ac64290a440104093222933f19f7d31591b8ad9b3f0b115dadd178b2b020221553fd3714615db224f7150710fd9bd90a3d) (wfZ 0x2d8a2a2804fe8e0ffcbcde0f013f5ffc711e0667109ed68f1f848a60f138bd3d6274391d439988584487ef87ae5ce291bf04cc917195cd33fa14c1b8133b95d0b226e8a18d1606893f41d3160c4cd2211a834c6a3028022c3ef0b815140382c68d27e1243f2063c863824dfc7c041257c7c4d1d40b840de2c421a3e72a3757e59517e78b2760bcb277f1b8244955979e6a5191c45c911bf320ad0f023da3457e29517e12963d4582f149dfc67e12250acbcf25b1191c45c9398be3087c11c7058ead1f9b1e1bcb3e0c5aefbc81022acc19209fc82820c502e12f1fa27e388f42fc6e507cc663dc460b86eb07eb64411a5b9ce5612e15aae13a390f468088691adb93e2293df17f2e479dc33f279ce07891f73faf8ee0190645a3e613d88f41ac810140a479ec051111eb8522a033309fe8260826ff7c3a620981ed338904b388210853a4c3a86eb0a90e1e7898382739a4d1e984e26df4ccb7408ec9542cc47810d6ce288284d0d87009e58a7ee26d99f997b799391f113b310541e78f4151abdfc2f543f8a1d7971e0bd37fadd59a83ea4c12550dc97767a741ba1c3bf0b16b39124c5d2d1891b76f36ae5514e2460b64ad9c080c21707fa8a02815b29fb9bf22d0580a7816937e8a9ab120f00966985204304409fd08231c45a8500a409fc41cb520b39a1a158138e0b57c9bee3fcda5809b8b48ff4056c15c8fb8222208f6a360a20fa44c3bc03e908f36aa0a44a444c1f641ad05900cf0b809cfe6fde7e74c06f1a67e80f60f92bc041066d1c110ae8a602b2179d5048508615c846824406744c04f8f2cfba7f369602ce2d29fd018b05724ae0888829da8d82884a94311f012a4284daa8291292789590834164343a2d8272217167432cc801400eb990e3111452593d1f519d40a05fd90a2d)))))) (wfZ 0x110d70a0a82808fa34fe187fdb87ab8b813d77fe7978f11c29798f29359f800618859593a72bf9af910d87fa35f3dfdb0eac58b2eff3972e88ba8f34044b9a42449a727eaa886aefc23e8dfe787f6e1eae2e1e5dfe7978f5f6e4e65ee967e04ae16564eceecfa523443f2af9c382cb4fe8dfcf7f7c3ab1e3c1937f9cb933466d4f85224bd2104897225c40a32e68d398a22427e4fe46fe70fdb0eac587177f3971324447627e4d0c85c9113f90ce0fda7f46fe7bfbe1d58f1e0c9bfce5c99a336a7c29125e9882449912e2051973666288505e685c1f81634c757f47bd5f3080480045415dfc109207d054041c8df987c6286a8a18bbf32c3f8a2e48c9e516092dec91885f01ce477d307cd065428357d31695495f8a38b3c9224287fe1717a1e220a841f7a94aa21a547a41044c402204e1b)))) (wfZ 0x28af2a28388e0b6978ca1bdbf04f8dd0bcc79e6fcde3e1384f44e98003ebcd9a32e4c99b25fdc102f0f517e57de3c7fdbfb03c3e60b9e019e523ed67279cd884e90aa17e10a1d4150102cc8dfb0f98de2ef8f468b3e95a3e253e12882213967da14705b4bc544c740bf1fe5f07f82fa2fb3b3fd5c42174180c4e4b10897c04907b2425d10286190ca412568892e5f286f7c9f1f42f31e0fee3c3e72f8f84e0bd13a6003d75fc7b2c97cf61a308261976420648704904f942f3afc7eedbf2b387cc2e700658fc564b2586cd028158cb61830c50c06e09f0c90225)) h (by decide +kernel)
theorem uCl4 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37:ℤ}
 (r0:weu x23 x12)
 (r1:wdV x23 x12)
 (r2:wdf x24 x12)
 (r3:wuj x24 x34 x23)
 (r4:wqZ x24 x12 x34 x23)
 (r5:0<=x26)
 (r6:wiO x26 x34 x12 x10)
 (r7:bZx x26 x34 x12 x10)
 (r8:weu x26 x18)
 (r9:wjT x27 x23)
 (r10:wvy x27 x23 x10 x21)
 (r11:zFz x27 x23 x10 x21)
 (r12:wdH x28 x10)
 (r13:wdH x28 x27)
 (r14:wqK x28 x10 x27)
 (r15:0<=x29+x37+x4)
 (r16:0<=x29+x20+x5)
 (r17:woR x29 x37 x4 x20 x5)
 (r18:zsu x30 x32 x37)
 (r19:0<=x30+x0+4*x5)
 (r20:zbz x30 x32 x37 x0 x5)
 (r21:0<=x25)
 (r22:wiO x25 x34 x12 x21)
 (r23:bZx x25 x34 x12 x21)
 (r24:weu x25 x13)
 (r25:wwy x4 x5 x14)
 (r26:woy x4 x5 x15)
 (r27:zTw x4 x5 x15)
 (r28:we7 x20 x16)
 (r29:we7 x10 x17)
 (r30:web x10 x17)
 (r31:0<=x10)
 (r32:0<=x21)
 (r33:wnY x10 x21 x31 x35)
 (r34:wik x10 x21 x31 x35)
 (r35:weQ x34 x31 x19)
 (r36:wed x34 x31 x19)
 (r37:0<=x23)
 (r38:wdV x23 x34)
 (r39:wgw x12 x22)
 (r40:0<=x35)
 (r41:wgY x35)
 (r42:0<=x0)
 (r43:0<=1+(-1)*x0)
 (r44:0<=x37)
 (r45:who x31 x11 x0)
 (r46:wiS x31 x11 x0)
 (r47:weQ x3 x11 x20)
 (r48:wed x3 x11 x20)
 (r49:ww0 x34 x23 x12 x10 x4)
 (r50:wed x24 x10 x4)
 (r51:whN x31 x19 x10 x4 x18 x3)
 (r52:wdH x32 x28)
 (r53:wdf x32 x28)
 (r54:wiF x32 x5)
 (r55:wkO x33 x29)
 (r56:zf2 x33 x30)
 (r57:0<=x19)
 (r58:0<=x20)
 (r59:0<=x5+x22)
 (r60:zeS x19 x23 x10 x3)
 (r61:0<=x36)
 (r62:wnn x7 x22 x10 x4)
 (r63:wqo x7 x22 x10 x4)
 (r64:wki x6 x31 x19 x5 x10 x4)
 (r65:wj1 x9 x31 x19 x36 x10 x4)
 (r66:zbh x9 x31 x19 x36 x10 x4)
 (r67:wjW x7 x8)
 (r68:wfS x8 x6 x9)
 (r69:wdf x11 x1)
 (r70:0<=x1+x11)
 (r71:zB4 x19 x4 x13 x1)
 (r72:zfY x4 x5 x14)
 (r73:0<=(-8)*x15+x2)
 (r74:znE x1 x11 x19 x37 x20 x36)
 (r75:zsc x19 x37 x1 x11 x20 x36)
 (r76:zsc x20 x36 x1 x11 x19 x37)
 (r77:wdV x20 x16)
 (r78:xJE x22 x33 x11 x17 x1 x5 x2)
 (r79:bZV x17)
 (r80:(0<=(-1)*x10+x31+(-1)*x9+x19+x36+(-1)*x4+x15\/0<=-1+x10+(-1)*x31+x9+(-1)*x19+(-1)*x36+x4+(-1)*x15))
 (r81:bZV x11)
 (r82:(0<=-1+2*x23+x12+(-1)*x27+x10+(-1)*x21+(-1)*x17\/0<=(-2)*x23+(-1)*x12+x27+(-1)*x10+x21+x17))
 (r83:woo x25 x13)
 (r84:zsL x14 x15)
 (r85:(0<=(-1)*x12+(-1)*x26+x34+(-1)*x10+(-1)*x14+x15+(-1)*x16\/0<=-1+x12+x26+(-1)*x34+x10+x14+(-1)*x15+x16))
 (r86:(0<=-1+(-1)*x17+(-2)*x36+(-1)*x7+(-1)*x4+(-2)*x14+2*x15+(-1)*x20+(-1)*x16+(-1)*x11+x1\/0<=x17+2*x36+x7+x4+2*x14+(-2)*x15+x20+x16+x11+(-1)*x1))
 (r87:qjE x17 x21 x31)
 (r88:(0<=-1+(-1)*x12+(-1)*x5+(-1)*x20+(-1)*x17+(-1)*x15+x37\/0<=x12+x5+x20+x17+x15+(-1)*x37))
 (r89:(0<=-1+(-1)*x21+(-2)*x17+2*x31+x35+(-1)*x11+x5+(-1)*x1+x15+x33\/0<=x21+2*x17+(-2)*x31+(-1)*x35+x11+(-1)*x5+x1+(-1)*x15+(-1)*x33))
 (r90:bZL7 x12 x17 x31 x19 x3 x5)
 (r91:(0<=-1+(-3)*x23+(-1)*x12+(-4)*x5+(-1)*x22+x7+x10+2*x4\/0<=3*x23+x12+4*x5+x22+(-1)*x7+(-1)*x10+(-2)*x4))
 (r92:(0<=-1+(-1)*x17+(-1)*x11+(-1)*x20+(-2)*x5+(-1)*x22+(-2)*x14\/0<=x17+x11+x20+2*x5+x22+2*x14))
 (r93:(0<=x5+x7+x10+2*x4+4*x15+2*x20+(-1)*x16+x11+x17+x36\/0<=-1+(-1)*x5+(-1)*x7+(-1)*x10+(-2)*x4+(-4)*x15+(-2)*x20+x16+(-1)*x11+(-1)*x17+(-1)*x36))
 (r94:wmN x18)
 (r95:(0<=-1+(-1)*x34+(-1)*x19+x23+(-1)*x11+x4\/0<=x34+x19+(-1)*x23+x11+(-1)*x4))
 (r96:(0<=-1+x23+(-2)*x12+(-1)*x25+x34+x10+(-2)*x31+(-2)*x19+(-2)*x37+(-1)*x11\/0<=(-1)*x23+2*x12+x25+(-1)*x34+(-1)*x10+2*x31+2*x19+2*x37+x11))
 (r97:(0<=-1+x23+(-2)*x12+x20+x16+(-1)*x17+x11+(-1)*x3+(-1)*x4+x22+(-1)*x7+(-1)*x14+2*x15\/0<=(-1)*x23+2*x12+(-1)*x20+(-1)*x16+x17+(-1)*x11+x3+x4+(-1)*x22+x7+x14+(-2)*x15))
 (r98:(0<=-1+x34+x12+(-1)*x22+x0+x20+x7+(-1)*x14+(-1)*x16+(-2)*x37+(-1)*x23\/0<=(-1)*x34+(-1)*x12+x22+(-1)*x0+(-1)*x20+(-1)*x7+x14+x16+2*x37+x23))
 (r99:(0<=-1+x34+x10+(-2)*x22+4*x4+(-2)*x5+2*x7+(-2)*x14+(-1)*x23+(-2)*x15\/0<=(-1)*x34+(-1)*x10+2*x22+(-4)*x4+2*x5+(-2)*x7+2*x14+x23+2*x15))
 (r100:(0<=x12+(-1)*x4+x5+x14+x15\/0<=-1+(-1)*x12+x4+(-1)*x5+(-1)*x14+(-1)*x15))
 (r101:VFj x14 x15 x16)
 (r102:(0<=x4+(-1)*x19+3*x15+x1+(-1)*x37\/0<=-1+(-1)*x4+x19+(-3)*x15+(-1)*x1+x37))
 (r103:wyk x17 x4)
 : False := by
 have r:present (jYj x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37) Fax:=⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨r16,⟨r17,r18⟩⟩⟩,⟨⟨r19,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,r25⟩⟩⟩⟩⟩,⟨⟨⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨r30,r31⟩⟩⟩,⟨⟨r32,⟨r33,r34⟩⟩,⟨⟨r35,r36⟩,⟨r37,r38⟩⟩⟩⟩,⟨⟨⟨r39,⟨r40,r41⟩⟩,⟨r42,⟨r43,r44⟩⟩⟩,⟨⟨r45,⟨r46,r47⟩⟩,⟨⟨r48,r49⟩,⟨r50,r51⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r52,⟨r53,r54⟩⟩,⟨r55,⟨r56,r57⟩⟩⟩,⟨⟨r58,⟨r59,r60⟩⟩,⟨⟨r61,r62⟩,⟨r63,r64⟩⟩⟩⟩,⟨⟨⟨r65,⟨r66,r67⟩⟩,⟨r68,⟨r69,r70⟩⟩⟩,⟨⟨r71,⟨r72,r73⟩⟩,⟨⟨r74,r75⟩,⟨r76,r77⟩⟩⟩⟩⟩,⟨⟨⟨⟨r78,⟨r79,r80⟩⟩,⟨r81,⟨r82,r83⟩⟩⟩,⟨⟨r84,⟨r85,r86⟩⟩,⟨⟨r87,r88⟩,⟨r89,r90⟩⟩⟩⟩,⟨⟨⟨r91,⟨r92,r93⟩⟩,⟨r94,⟨r95,r96⟩⟩⟩,⟨⟨r97,⟨r98,r99⟩⟩,⟨⟨r100,r101⟩,⟨r102,r103⟩⟩⟩⟩⟩⟩⟩
 exact (wyU 55 uCqg (wyU 79 uCqh (wyU 83 uCqi (wyU 23 uCqj uCqk)))) (load r)
private def VJO : RArray Formula := (b 57 (b 28 (b 14 (b 7 (b 3 jVmX (b 5 (b 4 (l (q (jVp~wgG~jVR))) (l (o VVb (q (jVf~whF~jVU))))) (b 6 zfM (l (q (jVV~whF~jVI~jVB)))))) (b 10 (b 8 (l (o zl9 (q (jVs~wgG~jVN~jVD)))) jVzG) (b 12 jVzH jVzI))) (b 21 (b 17 (b 15 Vmc (b 16 (l jVmY) (l (q jVmZ)))) (b 19 (b 18 (l (o (q (jVw~wjc~jVY)) jVma)) (l (q jVmb))) (b 20 (l (o (q (jVy~wf0~xN0)) jVmc)) (l (o zts (q xbF)))))) (b 24 (b 22 (l (o (q zMX) zpw)) (b 23 (l (o zs7 (q qUS))) (l (o xF2 zGM)))) (b 26 (b 25 wvA (l (q (jVv~whF~jVI~jVW)))) (b 27 (l (o zf5 (q (jV9~wgG~jVN~jVx)))) FCd))))) (b 42 (b 35 (b 31 (b 29 VHy (b 30 (l jVmd) (l jVme))) (b 33 (b 32 (l jVmf) (l (q XmE))) (b 34 XiJ VRl))) (b 38 (b 36 qHq (b 37 zfR (l (q (Xm3~zrU~whr))))) (b 40 (b 39 (l (q (jVD~jVx~znR~wfR))) VXI) (b 41 VY6 wv8)))) (b 49 (b 45 (b 43 (l (q (jVR~zy6))) (b 44 FH2 zD1)) (b 47 (b 46 FB3 wmc) (b 48 ws5 qyN))) (b 53 (b 51 (b 50 (l (q (jV0~wf1~jVj))) (l (q (a (jV4~wgh) (v 0))))) (b 52 (l (q jVmg)) (l jVmh))) (b 55 (b 54 (l (o (q (wgG~jVR~jVN)) (q (wgG~jVR~jVD~wi6)))) (l jVmi)) (b 56 (l (q (a (a (a (VIG~jVB) (v 4)) jVZ) (v 3)))) (l (q (whp~jVu))))))))) (b 85 (b 71 (b 64 (b 60 (b 58 (l (q (qoN~zh7))) (b 59 (l (o zNv (q (whJ~jVd)))) (l (o zNv (q (xqF~jVa)))))) (b 62 (b 61 wss ww3) (b 63 (l (q (wfR~jV1))) (l (q (whr~jVt)))))) (b 67 (b 65 (l (q (a (v 0) jV5))) (b 66 (l (q (jVj~jV3))) (l jVmj))) (b 69 (b 68 (l (o zts jVzJ)) qg9) (b 70 (l (q jVzE)) (l (q jVzF)))))) (b 78 (b 74 (b 72 (l (q (a (a (a (a (a (v 6) jV4) wj6) jVE) jVB) wkl))) (b 73 (l (q (a (a (a (jVQ~jV0~wj7) (v 5)) jVD) wi6))) (l (q (a (a (a (a (a (v 9) jV4) jVi) wip) jVB) (v 4)))))) (b 76 (b 75 xDb (l jXc)) (b 77 xNy xt6))) (b 81 (b 79 xqE (b 80 xsZ (l (q jVmk)))) (b 83 (b 82 (l jVml) (l jVmm)) (b 84 (l (o (q (qUJ~wj6~zYA)) (q (qUJ~wlS~qdR)))) (l (o (q (wj7~zPE~jVe~jVG)) (q (jVh~wgW~jVl~wip))))))))) (b 99 (b 92 (b 88 (b 86 (l (q XnO)) (b 87 (l (q (Xdd~wgN~jVJ~wjq~jVe~wkw~jVH))) (l (o (q (zXv~jVJ~jVY)) (q (a (jVT~jVG) (v 4))))))) (b 90 (b 89 qzX zC6) (b 91 jVmo (l VRP)))) (b 95 (b 93 (l (o (q (zXv~jVi~jVJ~jVY~wjc)) (q (a (a (jVT~jVh~jVG) (v 4)) wgW)))) (b 94 (l (o (q jVM) (q qdh))) (l (o (q (zII~jVZ)) (q (jVV~jVn)))))) (b 97 (b 96 (l (o (q (zBf~zJb)) (q (jPD~zAd)))) (l (o (q (a (zMz~wgT~jVn~whX) (v 4))) (q (FwM~wgF~jVZ~wiq~jVY))))) (b 98 (l (o (q (qse~woT)) (q (a (v 3) wlS)))) (l (o (q (qFj~jVY~jVe~wgH)) (q (a (a (a jVl (v 4)) (v 1)) wip)))))))) (b 106 (b 102 (b 100 (l (o (q (Xlh~whX)) (q (qgz~jVK~wiq)))) (b 101 jVmn (l (o (q (a (a (a (a (a (a (a (a (a (qFf~jVI~jVy) (v 5)) jVB) jV4) whr) jVO) jVY) jVq) zu6) VDy)) (q (a (a (a (a (jVp~jVN~jVa~jVE~jVD~jV0~wfR~jVb) (v 4)) jVK) zxj) (m (-3) wgN))))))) (b 104 (b 103 (l (o (q (VWK~jVK~jVB~jV4~jVJ~jVo~jVP)) (q (a (qUL~jVq~jVD~jV0~jVG~jVM) (v 3))))) (l (o (q (jV2~wiA~jVJ~jVo~jVP)) (q (a (wiI~jVG~jVM) (v 3)))))) (b 105 (l (o (q (jVj~jVE~jVJ~jVl~wgN~zPE~jVo~wk7~jVK)) (q (a (a (a (a (a (a (a (a xih (v 5)) jVG) jVS) whJ) zYA) jVM) wmX) jVq)))) (l (o (q (qeG~jVN~wgG~wfP~wjS~jVJ~whD~jVr)) (q (jVR~jVI~whF~wgg~wkZ~jVG~wj3~jVc))))))) (b 110 (b 108 (b 107 (l (o (q (a (a (v 3) jVl) jVq)) (q (qse~jVS~jVK)))) (l (o (q (jXC~jVN~jVn~jVk~jV4~jVJ~jVl~jVr~jVo~jVK)) (q (whF~jVI~jVZ~jVL~jV0~jVG~jVS~jVc~jVM~jVq))))) (b 109 (l (o (q (a (a (a (wkl~wlU~zDO~wgg~jVg~jVP~jVG~jVS) (v 0)) (v 7)) zJb)) (q (a (a (a (a (a (a (jV2~wi6~wkw~zZp~wfP~jVT) (v 3)) jVJ) jVl) jVj) jVF) zAd)))) (l (o (q (a jVN (v 3))) (q (zCP~jVP)))))) (b 112 (b 111 (l (o (q (a (a (a (jVf~whF) (v 3)) jVB) jVZ)) (q (qcQ~wgG~jVP~jVD~jVn)))) (l (o (q (jVU~VCY~wgG~jVD~wjS~jVJ~jVr)) (q (qx1~FzS~whF~jVB~wkZ~jVG~jVc))))) (b 113 (l (o (q (qFf~whF~jVB~jVg~jV4~jVh~jVS~jVM~jVr)) (q (jVp~wgG~jVD~jVT~jV0~jVi~jVl~jVo~jVc)))) (l (o (q (qFf~whF~jVB~jV4~jVh~jVS~jVM~jVr)) (q (jVp~wgG~jVD~jV0~jVi~jVl~jVo~jVc)))))))))))
private def wnm:=tree85 d (rL8 [zzS,qaG,zNa,zMb,zUw,zDm,qbF,qpu,qpd,qfl,zYc,qnZ,zSN,qeN,qd2,qnr,zVq,wwB,zkO] zzS).get (rL8 [((fun t=>jU (t%268435456) (t >>> 28))),(uIU),(uSL),(uMA),(uCS),(uC3),(uSD),(uU9),(uDL),(uCi),(uBz),(uDt),(uSZ),(uF1),(uAV),(uDo),(uY7),(uOt),(uCz),(uH2),(uAD),(uAe),(uSn),(uMR),(uFW),(uGX),(uYV),(uBI),(uAt),(uCB),(uBi),(uAz),(uU),(uAZ),(uW),(uP6)] ((fun t=>jU (t%268435456) (t >>> 28)))).get ((fun t=>jU (t%268435456) (t >>> 28))) 7 5 6
private theorem uCql {c:Context} (h:known c (follow VJO.get 87 false)) : False :=
 Gap74.udq (d 23 (d 4 (d 88 zzS (d 90 qaG (jU 4264716 0x3387c1a0fd65078929fd41))) (d 88 zzS (d 89 zNa (d 90 (d 58 (wnm 0x54151415a6ba425e905c1e62826f2c96848c38a40410432eb80bf881495eebe7878600de9c3d27907c15174b1577e9a42227af482e0f3096209bcb25a1230e29010410cbae02fe205647a6ba52f879e16d446e3a38fc3f520d8900f060a126201301ee8fd83c2d4e109be4e87e1ea4c70fc4621c64e7c3d642a1f9f0f3cca70846f9c3e87d49036100b41828898884e07282a2b7469714ca4f24ec9017c1f23187c08949cf0ea41d1bbf1a69c99989abcce0e074205c5cd81c64409cc4051fc3c1408642f1f589e534557a71840c3992211330204d7878a109c4e96dae29ae90fa81c444037c67e318881286bf7f203a1fba2a9a963a66587e99cc3e3e43d71129395c160b992be4cc9007f0f9d608126120a81cd0e20f6767ab108315400b9fd5dfd5041e07911a33) (wnm 0x151858d099c904ba04bfcb2988839fa7e3e7ae38eccfa7d25fa6094f136092ec9f9c93e8c828a04327b8fa7c69d631b33d3d0be9014e0d842f13e709e8c0209858ef3d5b707a6222cd6c8bc7955c2f0426557389d99690a5ae441dfa7e3e793e71c7667d3e92fd304a789b049764fce49f464145021a39c7d3e34e4f318d99e9e85f480a706c21789f384f460104c2e6f8f56dc1e9591166b645e3caae1782132ab9c4eccb4854d77b166a58a8e9320c1895932142b2a824cf332d6d747cac863a87e181042bfe0a145160d81cd08879a8620e116145f35a686c61f8f7e5d7d8ce3371e6079fc000f1f1f43c883309d8e3eaeba93a4630afc9ec51f8f0af48c4a89eba3e2ad9882171fc7ed78c72c36f1e0f81ed3c00172d211e9244bd4534b1085704325f8fd7e7f2bce4bcc1738edd7bcf1e5c000f7f71cff5d725d7e3f9e8ba1056c87ab731efdc8f05b8fcedc7bf800919f878ba010e5f2e3ec885690c12ef5cad7ee0783c26e3f3b71efe00147a9368fcc72fa3c8ad490b15ef8c108e31c368ef1860c030708f4581020a104281401c8ae079a861fde381f08de3f9edc7dfe0825da64c963d14797e8f92910ac3153d3605f35bc0ef8bf93afcafc7fbf8ffc5e3f6ee77ff030180e032396d363cb51936d5e5ff47f9190c4e741931313f8588f07afcd6578bd2e797079af1eaf7cb8006705efcf975f465d104f3e1ba5ce0a03a0582309c030080a358730010044c35094440545304c5a20c1048173103f47a70f1f13b47b87e31abe10844a31595494f23125253e47952269d0986e8763f6ef1f758db9e9efe0023ed653693c2eba13f9108f8b11eba189fef9ae0075e1f8fe27aedefaf1e3dd93bfe0810704eb9b27e58fb44eddbff24889a7c4e987a77623f2f2f55450dda6fd0004d39575dd21026c336131bc7c7f3c71cb4c33fe3ec001753676c84175c4d742733ad1f9c0781e099cf1dbc7bfc00053494455875d1f115d40b0be47f11618498e143845e8f7c60c104021438b8d810184084c2e038d3257)) (uU 0x814910481231048063))))) (wnm 0x110d78545054aaa91a742955229e90126796490e236bcfc84e8254d04e1784625ab04e1edd44c109a3e8cbe848c4c424257009a8e0b45d894e0aa469d0a554c92024cf954a434423222120204a52422106a1e0f)) h (by decide +kernel)
private def wkF:=tree85 d (rL8 [wwB,zzS,wyE,qfl,zlf,zqK,zkH,zDm,qaG,zsO,zv9,zsE,zpJ,zNa,qnr,zSN,qeN,zyG,zyk,ztH,zxu,zkO,zxV] wwB).get (rL8 [((fun t=>jU (t%268435456) (t >>> 28))),(uG0),(uBj),(uFS),(uGu),(uF),(uBi),(uEO),(uYe),(uEA),(uIe),(uDt),(uA8),(uBb),(uFX),(uHk),(uBh),(uAe),(uTG),(uIr),(uZw),(ua0),(uIt),(uaF),(uAG),(uBq),(uDs),(uSs),(uOU),(uV5),(uKv),(uFG),(uG2),(uYh),(uGn),(uF7),(uAu),(uE1),(uCj),(uGm),(uB3),(uS2),(uFf),(uHr),(uE3),(uSW),(uCA),(uVA),(uE9),(uBT),(uA4),(uaM),(uF4),(uGq),(uUr),(uEM),(uCC),(uJp),(uI),(uQv),(uYT),(uCW),(uDA),(uWF)] ((fun t=>jU (t%268435456) (t >>> 28)))).get ((fun t=>jU (t%268435456) (t >>> 28))) 7 5 6
private theorem uCqm {c:Context} (h:known c (follow (follow VJO.get 87 true) 76 false)) : False :=
 Gap74.udq (d 97 wwB (d 74 (d 96 (wkF 0x74b0ba9a22e06d778c499223cb87263d8915e4c999020d1eb793fc78cd90c47ee0dd5d3648f289eb8e99e9c97e98258f20868db727f0fc3cda190dc886ef74d923ca27aeb868ca2fd863a31bdc9fc3f0f1b42b178d96ba30919110f17170359492b030740be93e1e18d8838c10a06607229aa8e5c9903e2408a39a0d9ca26dc26144514d3046c92970fc90c44ea8e5c9903e2408a0db41b3944db84c288a29a608d9252e1f921909c4859abab0302d4f110c2072c3247278b924980024755f1c6590a43ee05d4f9c499223cb87263c9e579326700835a4d5f4aa1121785cbe2e5ca0faa9e19e0b8cb25de1fa23aa83c000a8c1864c4c3003dd0bacfc4c911e5cb832f93fc061d490bd7d220cc548520f1f171c83ea607607244761f88ea849f1050931309c0e19) (d 20 (wkF 0x74c62abac8762e2652103c30fdb7eb8f31f81f6ec58107f263d8a02bb083c41f4a06a16a3d29fb6fd71e63f03edd8b020fe4c7a25404761078ad281a85a871e187f9fdc33c07ad9d10c20534741e46a05155d1043083f48890c0fe947f9fdc33c07ad9d10c20534741e48a04155d104315d22242f3bad324442c1c90221008c4c5f140d017379dc8ba22584af58030222c738120e3c1040820f07c0eec4ca421fe7f783361c9a3f8b32ac88f142c0894bb33b121842a33950f5a0c0ff3f59619e03d6ee1842a38263c8b40aee08610ae3c8585f4a86d1fe7eb2c33c07addc30854704c791e811dc10c6f1e42a2ba13a64891615008c804884c8c0ccc49cb884a0acc8bc842627bec06308803087e2790253887f083647236175905488d0a39) (wkF 0x2a3b6190ec4d7974a4786269fe8f8e7c9830e1c780f8e2c47c8be2200332a0588b4393044415c3583bfd1f1cf93061c07cf01f1c588f917c440066540b116872608882b86d079a961fde0cd9b03e3870e0bc7162bcb606701db8f3bf109f0b0cffde0cd9b03e38703e178e2c5796c0ce03b71e77e213e1619c38d3aa7ee67939f399d11e21e91e21e7e63287b5b6490804dbea903a6b91cb68b5d309b649e1208f0c06b86424c46805b03aea5fb8fe7cff9fae823de823c14d7123deb6725056deae026492429afbc4405739e5453d616f84948d00a807e2384bf7708ce338c6f2bc2f3bc7362041005473000f14cd703c4f11ddc83048147c17611dfe7e82c71e2d83d8080122c7031e0c2041a1081decd4b0f170c5d7edbf5f18fc0fb0dd3e171bc2d6f25c4174e8ea933a9f55696e83c42b4874f7fd7e18f63d8eb8e99e5805c227fa66d9ecc1e4808a64ab0b86f7447e6e3f2e478238f11c23df0139e5c38f467c8e140df811df443d7f301e10ae0215643a12425342701dfcb8f81e3c3ec605c17301e1782ee4bd1aa1bc0bb0c8b93ce87014a2b1741c44a704303d9165e0c070fdd3f0c7b0cb3bab8f9bdcee7f2608047f5c3549f34f6fc2e81e5127cf1ec828c91008a07a62bd9c4e93e53c4ca6130a9a59685c12d2c66cc588443f994852921b9a7d74b24321110ea11129de57b389d93c4ca6130a9a59685c12d2c52cc588443f775214a486eef3648642221d42222b9e9afde7efabcb562c58f7065c5832663ae5c99221fe9c593b56be7706487922576418848784703dfbc9d796ac58b0f7065c583266cb97132441fe9c47276a6e1ba41e488aec87adf7ae5a8fe6798fc6b1bab8f9bc7bbc61027f4db6dadf7ba0f5f85ac71e18ba7edbf5f18fc0fb0dd3e371bc2d6f1882e9c24ea933a9f566dd07885690e5ae4fd7f898f9a3858faf8fa79f9b9b2241b1823cd36d3f2367f2803485128561eb3ee88fcdc7e5c8f0471e23847be0273cb8f1e8cf91c281bf023be887afe603c215c042ac8742484a684e03bf971f03c787d8c0b82e605c2f05dc97a3543781761917279d0e0294562e838894e086071fccf31f8d6375737378f778c204fe9b6db5bef741ebf0b58e3c30685cbf98c2c7ac2c1c8c2fcbf2f972742e2512e531f6098ce0bfa9363035437ec4394522b04612252fe98df8e9dbcdad8d8d8f5f3657cd998b9a77e6cc943ce8615ea9ba957cdbd87540694aa54ac1ca48784f039bf1d3b79b5b1b1b1ebe6caf9b33173b3f3664a1e74318f54dd4abf7eea80d2954a9588ab7fa5a3383838f383939fafaf87ab0a58f5a4817e285745c286aa345c45cfabd584a5a1d5176722c1395f745fcff45c6780bac32cb055c2190c50042e08af8790c2404f0b219a9cd05fae7e58fb2e4c1389e9389e13b253e32466dc79606751932e8cb983366011a357e4444f9bf5d3e0dcf1bae44e13c57a4f15e17d13aaf8d941bf047745923a766d5973066e00a850ac8e898973f346c30c7b0cb27e3f1f3ab040a3da613d4dd35dbf606abf0c46f74658910a51))) (d 59 (wkF 0xc6b0bebac8324608f6fd101d0833d0e4ef8204d85034070b4c7d7cf196186c98279db3fc32a47fbc20fc5f22ebf3ec04004a78057a469fc41687cfa4c42010d891604089123da0ae46768f830cd88052072211) (d 100 zlf (d 88 zzS (d 19 (wkF 0x635d3a113f3ec06090be410ee12fc7f0831b7083fcfe8f19e03d66984f1e73d724469870454be67c8690b35e5c3c303fcfee19e03d6cea840a68e408f235028aae986107e9112179dd2bfcfee19e03d6cea840a68e408f245020aae9862ba44485ba75a547863fd9fe603f4c9a7366d07e40c0a7ed7c2e5a07e783a417355c31cf97436667680439b787fb1fb81fae7c593066c28e4702445d102783eca757c60010207e487c87d5f131f071debb9d359983bd307535693646223331e674c9f1b55d8788090908f8d14d10f2e80225424241a15b48021209180ce3cb8c741f1491c5c725f54b0020819c1046c382403abcb7e8fd676766becbd2b97fa454ade55d47e8f31e6d1d5fdd0395153387787b2b47fac7e8e1300fe4623278dd03f88064147362143f901d3c24808483603961755b29aa81ea6183eb3f7c9e32c30d9304f38a810792198108621f3d20c215e10c6fffb3ef98c6b18d99ee6c40fc7e4f567e60f10af213ddc61f59fbe4f189e30c364c13ce2a041e48660421887cf48308578433b7fecfbe63193cc63667b9b103f1f93d59f983c42bc852c7a67e99fbf0c0b8e5c38762604f9ec489b3e987239fce4cb7e10c24e3f4cfdf8605c713e3870ec4c09f3d891367d30e473f9c996fc219d9ee9d08a8da4996341e183fe7f42eb87163c07c0bae3c7a732848b151f23a29f113d429922648ab9290f6beff9fd17af0713170f0b2b1b1b4b35330121655f1a05351b650535213121572522055dff3fa175c38b1e03e05d71e3d39942458a8f92514e889ea14c9132de4a43ba7bedf28349606211181c0a48650ca1c43713872323c4de273783ce2c20903ca28347887478a55d08a98e187c0014019838f0b275748c0c22a3c2003a6fb1c421204c3284e239fd673fcef478413f9a36ead24cb7b3e54470c750fc3020917828518603a078a3c31fd1e33c904f34ae14c817600ba02878128a2b8b2144de9be3a3060c58306c3c7302078f26a3f0182158414408502c039fcc30c90c92cb0cf1d8207e3e6bf0c20af88492f6fe13c07c0dd8dd09c73e6cccfb080e3f1bf3e3e7f0819a900c40ed47863faec0b8e7c3890a64c1f6244ffa61484cfcf3e89922af842f938fd60c18f06140af3020f9351f27903042b08288109856073faec0b8e7c3890a64c1f6244ffa61c8e7e79f44cb7e10b63e5b) (wkF 0xba52503d8d0d985c31929ee1f3029a66cf9b366408640e0c6d423900b968278e401e20d9cae1cfff2b3822a220d02bedbf200ae90681f97c3e7f12afac6a4c278085c6f442113c4eef1003c442fbec5e9eabc7f5d9dbc1fd83fb462f13b614247d375cc730fdc1ea4f8fc1e873efa86ce94626051b368de4b4207ed0eb26cb09f097cfa97f7f17f85fe75817d2cd6ae57170e288540a4478fbfad3ebc311a894ce1d77e0925a1d008eba121ece84a0297c02152213102195c4538184d4b850075a309fedffcf027e9e4b01984f7335a13f231e07146816088772f413f3c67c20e678ae14534302481cbabcb7e8fd676766becbd2b969a43414adf23f4798f368ead2c8e8a99c38e7adb34c3e3a3060c58306c3c4f60d9469f827e0a2451e1301c7e4f18d234ad630fc8f3615e46b13c1ee39bf84f01f0376374271cf9b333ec3c393f35f1f3f840cd48060073f98619e48239619e23f06719f809f07b7e21))))))) h (by decide +kernel)
private def wjQ:=tree85 d (rL8 [zlf,zzS,qfl,zqK,wyE,zkH,zsO,wwB,zDm,zyz,zMb,zsE,zSN,zNa,zqZ,ztD,qeN,zBS,zvk,zp0,zsw,zkO,qaG,zAW,ztH,znC,zAl,zVq,zxu,zpJ,zBm,zBM,qd2,zw7,zqp,zxQ,zBQ] zlf).get (rL8 [(uEP),(uGq),((fun t=>jU (t%268435456) (t >>> 28))),(uSy),(uHp),(s 4 10 18),(uAC),(uCc),(uU),(uDt),(uZc),(uTM),(uK),(uGE),(uPs),(uD1),(uBi),(uXK),(uMa),(uIb),(s 5 7 13),(uWY),(uGw),(uFX),(uDv),(uVC),(uMg),(uHu),(uAe),(uBs),(uIv),(uEi),(uYT),(uIy),(uQh),(uMX),(uS3),(uHy),(uAz),(uAD),(uON),(uCH),(uA3),(uGp),(uE9),(s 5 14 18),(uIu),(uEU),(uBp),(uDO),(uMJ),(uR),(uAA),(uHW),(uVe),(uBg),(uDX),(uHn),(uU2),(uFS),(uHi),(uOw),(uNB),(uFe),(uW0),(uJn),(uIi),(uOB),(uQl),(uZx),(uOS),(uUh),(uIk),(uIX),(uJb),(uCK),(s 5 7 16),(uKr),(uMc),(uHk),(uQP),(uSx),(uWF),(uA9),(uCR),(uTV),(uP5),(uEM),(uAu),(uDN),(uCj),(uG2),(uS2),(uK4),(uES),(uIg),(uF8),(uKA),(uDg),(uJX),(uCW),(uCB),(uBI),(uP6),(uDq),(uQG),(uAj),(uD5),(uBW),(uMR),(uCr),(uOJ),(uGo),(uHO),(uWl),(uGQ),(uDZ),(uAZ),(uEe),(uEY),(uJx),(uOo),(uJz),(uA5),(uD3),(uXO),(uNE),(uFD),(uOg),(uAV),(uKl),(uPo),(uEl),(uJ6),(s 4 12 28),(uFg),(uAv),(uUt),(uG5),(uRP),(uF3),(uE0),(uE3),(uZ3),(uCS),(uD0),(uIm),(uGR),(uIR),(uOU),(uN4),(uV6),(uSH),(s 4 11 27),(uSM),(uVY),(uAd),(uHw),(uNz),(uMI),(uF),(uAL),(uMp),(uQu),(uC1),(uC5),(uE2),(uCJ),(uGN),(uCI),(uAS),(uLB),(uAt),(uFx),(uTC),(uHM),(uIE),(uLX),(uaO),(uBA),(uDR),(uNr)] (uEP)).get (uEP) 7 6 8
private theorem uCqn {c:Context} (h:known c (follow (follow VJO.get 87 true) 76 true)) : False :=
 Gap74.udq (d 58 (wjQ 0x191741b60120a0207) (d 88 zzS (d 108 (d 17 (wjQ 0xc8ba7626147e3cde19717387f02f71f447491fa0aa411946604187651c650d0139a0f170c13fafd5747c0bb1704e310f7e2668c522088bc2d2461309213904b38e295cbc8388d0e88c05c64627f5faae8f81762e09c621efc578a44111719969230984909c8249c714ae5e43e03e325c9fd7eaba3e05d8b8271887bf133462910445e1692f09a213904b38e6f2f21e01f13fafd5747c0bb1704e310f7e2bc522088b8ccb49784d109c8249c7379790711a1b10c0b8f0c3fcfe8f19e03d68fc0207f9023c892805f4150c20ae3485a03c67fcfed066c381128f20080fda71ec18006060dfc42800e2a220219) (d 99 (d 89 (jU 4229773 0x7a67490f20c0b9cfb39da3) (s 4 10 18 0x22209180e12ccb22e04345cb620c83044162053e2fc11)) (d 97 wwB (d 21 (d 105 (wjQ 0x14436d1766460cd51a3b5aaeb66417d49c9fe1519676aea49cd40cf311ab95d67b27f36a6f0801fc613cecb781185945410f1c1022981a0ef75ed686ee5e08999919bd4ddd18fd5205d206048b849554d1e1806fdc941e393afa8fed0f9f1582f74b25a04f7728ee48fe58603065fc90f821f087221f09fa47eac7058275e9d7e0a2819c1680ba4b5dcee58a816a94d4c2f764ea44a50f0f3d6035204716efa8f90002f8490d0c08205c79aa685fc74afbebf630b78678c3d3c3d1cbc3ddfb6308084705f7e9dd339b9b91a775feb8ca1212fe5fec20a46845702fafb9fef9f1fcdc9855e3467d7af0ea0746fd98e1cbc19e8df30de7e437437d87f71bee679726be6bf612423402c81708aa4d6b42418403033cd7c5e8e7fb5fcb0f92cd61f2f87cae3f0d8bcd64b04020cec74789c4e334fabd56282413c9e3f23889e17c7e9afbdfa7cb05e6993f1f8f9d5779b630c3f9e4d933eb2d9f2ece594fa7afee4410affbe3dbf83ce796df9c7584120f1a223e2efae380202be1684f8221d1657242c1008204823c796c675c5b0a301c0fe0d1d2cdca141650911041406e4a421f) (wjQ 0x512968305d9d9118a391728012346ce6638499e1d655ca91e12907c81e5fa3faa7c771333234f374b3c3a30a0a3479b456511be1fdb531a2159a570f097a232a435968e3259b2682afa43dd4c28535bb72bb158d3f85e49c04787f5dfd7b3b27033f35efd4ec0001ac53d73526f1fdae94ac4094515c3823e3fd77faf73b934127f35f7ea3b80402d5153b535137c7fb5e94571092854ae1f117c8babf9fd0bbcf01728287cb1fa48821e42d089ff400278790711a950d00b8f436a15faaf04fceb0992cd66f33919c3cfd60c06223c17d17cddae3715a7d7d62c263388443cb945f1d68c4c0a366d1bca708f143ac9b54e3c2420e5a4affb1fc71301fd191a79b91c87461414a7450fd7cc68fe12435221a017018412362b05014044532ba22e45681c0c42268246cbe210b47fdb645f147ea64d867ec387b8b4e3e447a9c6d40a72070e2020510dcff08683de68d23cedbacff60904ea49a40ce32390338c8cc4cf99a92cd118a454ca150892e5f4a3c451de5c3d79b5ad0da8307e77e9f5fc783f63f678fcf62117c9a47a691eeaf2f990b656190e7340e1f87f778df9f02eb3d5f01ecfbc00117ef3eb63e0fd3eb10833e0fbf0e05f9f0bfb5e2e9f2fa4ce6735798278fb4c080446f1f6ff8cc46bf2facc48444f9f88037c5fb5e13ebf8d813ab3b57271e1ed608088e1e9e2e7e1e667fe1e3e27eec50919c411ae4c0b18d7226438f1e78859ae59541305d16ba3e138cf25181fb7f1d81f4cd81f47d1f1d19a74c3065684f132bcb5762fdb1c46ce570e863f06a6e04350c3ac729e4acb5a6dbdeb1f59ad3e24da67bb6ac28144c35460a4d2eca952974d2bb4652f3d5e969af5951287f0e984189108c805c7e8782e13c4fbf3cf5f1f12c0008f9d76cf116f2cff1083f7f03317e3f5c0b84f13ef66cd81f47d1f1d1c930c191ab43e59b1a6c99fb1c58fdfae21f0b7e22726f8ec5be1b58bef3c2323ccf5f2c3b37fa3c08020d71ed3714c931dccf5dcb71ed4f12088478c23214c57971aebb7a1926afa19a4800261a3ca783cbf3ea88423e190208d0d86c05d02343935e4464ca512f44981714ebec9cf7279b9dc3f6b47d62115c69e3d723634b8799446b8bc1909f18279dfcf7f6c5de0fee3f8ebae18f177f8820f278a211b4792cc7cfe628ac4d0f84b8abc1d1c279f11ed91fa24e213c24e78938ba5d2e0f1e45ef893950a8794fcba3d78ecef1e24ed4aa562ae8ac23cc47eb2fdbe583f34c9f8fc7ce8d3cc6187b45118de39dbf3d9cfc3310e5a0252424b)) (wjQ 0x2e2821c8ba14fe3f61db07370b273f247101d2765016c1c20101457710377fc10d8b38c0f0fe0b39e7af8f19e58002e7e8e608af90f58843385057dfa63dc7e90af1e243ac002eaf08cd20fc8fc242ae3cd5e8e7f77e1f9b0f2b3b3f73f0376aeac0808ac7c2d3ed4d0be9ba2f562444ce1f14f5f932f6c3ed1872f2f1c3ed582049d393ba1baf5649115990c0a3bfa63ef1fd11578f9483d70412f4f92c877481d725001785c4fc06ca1339209740926e6a13))))) (d 91 zMb (d 103 (wjQ 0x5f5d176122c1efc42a109e81c69e7d360110988480ad5c1233e22793d65f4711d089842208a38f975c210197411e6ad4c2181c67a3af3d9ec9a3f681270e8d9893045a3d1514570a8c7c364110c6dd7691abd3a748e44b8367f41025e4c5b3162d0f45123386261cf404718f57e3f3f8f629e1a3fb81089cbf82742f89e71277cdf0a19c3424e3a73a8304f39eae9e7f75b97e65347f680423f84f93698a5848fd1e8288a0ae0e535281f01786c2c82238dbd7748eaf6767647312f47b0c0c5f27171378e2e2e87b1c2c2b9b90e4bf9e808e89e73d5d3cfeeb72fcc57c4d1fda0105717f09f0e971389c1e3f47a090575887c5dce6204601ea07821608b4409104380c4a0128ca011f0da400f983e10f8a15112bc3f2de25) (d 111 (wjQ 0xc6c8ba3d1fbc7cba67d31e3af1b8f165e0462448bf5132d05092950c00bc3a1c2e3d0354142408246bc077d5d0e7f2bc411ca7b475f592cdff1e9145cce17126dfefadf9be41ca6a503d02e07) (d 94 zSN (d 100 zlf (d 98 (d 22 (d 21 (wjQ 0x298a0d0b82089f99f5d41c93870706fbfc28dc9cd8e90518447c51b434a874dd9d89843948eedde4a003ee1361f1f242262a8dc54b9e675212a3f76b4d0187cc3e5d673e8e3e692c98d8435611748aac8466453e0153582040624701048b2c89a511d1b935d5fcfe83de780b8cee2847583c8884d23a090623c448548be931691ae6cb8306675cf60d5435c27c1466a3c2602f7c3c30676f8c781f7cf809c316cecd8a24bc59210f91282287a39024cd1a24ae212103343822017e7df3ca1f04ef930e02f017ee4f8b26a138443e44a2891e45685226cd93571290819a1d11c0bb3b7c63c0fbe7c04e18b6766c5125e2c9087c8c4114311c812668d3788487689c6078af3f4d79f695961c37557f84eb9222e9db445cc0d2453c7a35273c8792257c43f43eaf3f4d79f695961c37557f84eb9222e9db445cf0d2450c7a35273c87937e21ea171e7977fbd19a3f0ca3eee347f945074799a68c991a67c99b2308ed1f00d42e0a6f57910d078e3c4baf1bead18691b81947f5868b03bcf10ea6a9245d1c96b4f491323ea4ac8f847e1de7d2155881c9350a2b645e2368c281d66fa3fc719a3ce03c4ae27d02988c4248d0309803a3c2a1a41826a5c3402fe9f3edf7dbc4799c4715cafadd3b9fa91d313e7cd93aaa2bda0ee35715cff3afc52aa229ff557626f93bf31bf32f693c0f748dc0f7043c32f6f3afbcdf1b9982e2b3b85d2ecd7c5c83f871e7c9f12cfb8c4c8a036811c8226480227bc78f93bf31bf32f693c0f748dc0f7043c32fde37f78bc7f1b88f7171b890f770ba5d9af8b907f0e3cf8fc5e571ee428a68786102e3e67cdb4c6498c306f7ec10a8e08a38c282833e138c8637c2189e7f9bf3ed7192e30c1f6fdb23a48a38c2828b46139e7e10b0ef90945d3b137e6df97e1a618e76c6c15f2132d3f908ec830c94805205c786145352514883860c9faf70cb0c3777b0f5c9079513095fc1e02d0115c2a3ae3c397ab86f8bcd9585839dd79fd800003979af3f747a71e7620408ea621c1cf17267a7fbd3dc3e375b8dc3ebcb47bbfb8381c3e72b937e2cd969a6e6f9fb9500a4505af120e3ad3716ea22ecefd52683b5f5ef167d180f8446fc90a7ba10130c2c0c04b023af8ac6a44a8b280d9e47c2b36e4241) (d 7 (wjQ 0xec1174444fdfea761381320239643ccc39ac84908711bbcece1d0920c134321b017127e3dba36cc798378d1a17644e98ff324c99558094862c815c861e6cfd610f4ff8f110c0eeaf5e0e3e0e1606862277e04043e5e9a028ff0a150a5038d14a86a05da85b9e76ba21f0548c46c1380007b84e565f2108bdd01f1104cf7c3456e75f6ef0ffb731f31f5346f437c727308082f02b9f2f1ef3e72723234ef071f328482623932f2626aaf2891d0dee11c1144708da8c491690875fa7227a3f0a55394a7bb1f77a9de5311dd21d45252a9c12ac824427265204eaa72e3675c7b452988025ed0bb42e8b3738fcce8cdcdc0fd391d5448fa36263e856708444de4e050fa4724382ffa91ee9dc55b6e3dc5a7468bd02353244f934260409114e4e037b067439321e29fcabe266ac7b816e380554ce8a8e9cc1a4450233a288ef10890ad478f0c3241518bb81370e00854674305a212785a064895118ce860a3448fe108487689cf92cf64d0db71fb80fede6d3680bb4d472af083fb68fc562b3d905f7f072bd5f82d3a89c02487187f416d74428a68845f02f920a8c5dc09b870042a33a182d1093c2d0324628896743051a57842121ca97ba26be77d07bcf0175b3c29889ec1e44522b3c288ee90890ad478f0c6cd3ed1e0b9fc7f02fba323d963ca269679e4c4688666b3618648f289fa852840c90e88a05db35f71ec7e3f03f68d2e8f1042dce7262688c95be120f107c2e1943650e6cd3ed1e0b9fc7f02fba323d963ca269679e4c468a665b3618648f2aea14a1032438220171e2218487efc37ecf01e6011f22eff0411c47d1f3d313c4cc5253216130d13f8a551a38b88bd8f072c8e8865fe04085889da4d1d8a4f1398512417426298789dc8a92a1821cb8f0f0044b210885f0d845cf0691a024953258a808c1c608603c02eeedf7d6c4d0404243cbc80ec4cfcc5444020c3042215017a6383e58fd37c8870a49af904c83e8cd3d5112894574c84bb20c137dd20cd0a1a34089625509922158d1103899de821c8fe5288ef24e0c85c94473910c197286190d87a68370c0606730552ee018b80444beaab37c7e1e3f80c1212e1fe34fe20a136160e817b4ba133af38d0f7380f52394768d849128220aaf027c490609a950c40bc4d278f46387e2591888c07e3794bc208cc582b84e95c78ceea62381297f5c23cb2cb2456d7dfdf5442549e3b) (wjQ 0x1410cb4d2641c7103040c0cfa04394d0c660a283cc5eeb3afb53d8f9f0f1f0943d958880028398a9ba868e041c68a4c3102e3c31693deb8eeaa9bc73c494a3c11a6b26cc1116a32c49ec9d229177e1a9e776da70103b05398b2c8110802004161302104a1522081215004e2012026201228410fd87930e7f7f38b366cbfd808007d42fcfa060815d884ac1ce7f7f38b366cbfd8103e6d9e7d03040aec4235fe3b7f0df99b0e4d1d917cc4000e47ef5e9d9d79e8082756217ac7749fb979df7a79fe7c7f92789d7750203a5f9d2fa6e3c991270d3bbb707cbdf0fd7bdd3b1333f7fd4fb3c09d642743678d8e610e9211aabf887817f1cc84864bbc78639fbfe8fccd817a642f44e78207c58b162008c928a41df88b80608251a65243d5ce38fdff47e66c0bd3217a269e081f162c591191f0d1fc780304118b32721d2df53fdfbde66c13a644ef4f040e8b16248f9461a85fa3c0183f62cd190dc6398fdfe8f9340ba485d129eb629a444930a3f1cce8a64c85ab5dd8789af992fd9f6783f591fa9d37c337ac59c7abbf427c2859e307bbdf6dc7b8f4e9cbda376c510ff2e6cb112a6d08004cfc978401122661d1ffbe325fb3e66c1fa647ea79e0b1b76dca34de7f577eb052c595db90d563aba1dd292b1340001d2d62113d307830c10704805c9cc9fcf67817590ba3d1fdb1ba4d5e10ae8edc2657e25))) (wjQ 0x1845cab645450424574e2303cdad23cd5801cfde382f69c0f05c1364c0f44efa37e4c002e59a5a644ef8f44c84267e1ca7f7cf0e03ccf13c31e0c5af3e0003356ec20826705102140b40bfcf9e78798c7e3f5e7bf8008b949b4da35fac885ac99685acdff3c783dc7e3f5e3dfc004ad64c39fd78fb221584286aed374ec4c3fcfe8f19e03d65fc440ff8e970847e21034f083f9fb82686200de004594c4014ce0046f00359e14210ada38f5a0c7f9fa1ec3b0e07985dc622c43898f22d06ee1188ae3c8304d0b86605d9566d1fe7e87b0ec381e6177188b10e263c8f413b8466f1e418268583202eb22ac2ed4c4c3e968f75334998ccdb4f3611a820d84406d989e13b3f1e183ee8ef4f34798d9aee6c4174e121ca828f5f307885790b19b8fa5c7ba99a4cc6cdb73620ba7090e4c22037983c42bc85acdc7dd1de9e68f31b35dcd882e9c2439d041ebe60f1be42b65e4d75fe7f783260c39dd884057e8c5a5c07108f62123075dba181e51491e4ddf6efd73707e1f07c37ef37acba57c484dd3381eb33f71fa009cdd0d993aed31f4b47ba99a4cc666db8de46a4873a0880dfbc84cc7ee9144df22200ff634ed7abc1026a2c1a02e6a3a45)) (d 21 (d 74 (d 20 zDm (d 15 (wjQ 0x3b043e934d5d0be747fb86780be7db1113f083c88e5dc77484484edfc5d2f4b3ea2e2f3bc0b357d2be15f45796fc8ec58bc0f1ae445a28c68da0e84aafabe4b379fc4b6eff3eafafabac3e3df04b9e9fc9fc9f9f97d18e7c1e0f7d0aad04cb64ca4c949157cfe8e3fc7e259c79aba1f9d1fd1e33c07bcb0c911fb10864314011645a0477c431bc590cdb7febf0c7b4cf5c74cf2cd844db1ca04d925df24045f854d9fe7d5f5f57587c7be0973d3f93f93f3f2fa31c9c3c1efa142df132d93293252455f3fb689578fc4d6bf74f2ea11) (wjQ 0xb0b956cb088a166bd919d590f8879e387a56cc5e47141b12093c1c7d1c2a83e5cc18fd62082382349240185255972423fc4f43391e15c1781352e9a0822da34ea7d37cca57742539410eed0b4ad0b4d4f9fea5358991589624bb591643ca6758961119ffcd8c5d97c3e10f0b1380b1291173f0f8a6c4711b6369cbe3c3b3e66368a83687ca1ff4cbec77d7f8ff1137f8f4fe3d7d6fbc2aabe795f3d7cf3eded4bf3d5435bd7e5f44381f2db4ec4cf71f9fb7c86be19860b76bf1785e2bf1793e0c7d77202565d87e6006e33a6e3b936de03bd6825c07181ee1fdf6fbafc7e16e7adc2b85f56e15e1f8bf6eee882538ee1fdd1b527c936a6f86fb83c41f2b88f08112201600b8f70fefb7dd7e3f0b73d7e15c33abf0af0fc63b77744127c770fee8de93ec9bd37c37dc1e20f95cc784089100b005c47c23cfdfede21880cf220b1c62188b1c6251831f6bc8899923c23e7836a783e13ce7cd0487fe4430938f9f4befebff1ff81ae7cd754b88fc9af0ff6abcff890483cb3d4a1262416d20aa2dbd798f26b9ff99148ac49a2e3f718fc3e7c97d7ebdf8f7e358f4d74a5c23f135efe555e77e120483d9fe2df8c7cfa6fe8f5ebeefc4d73df9488514fa9cc7d189f7f1fa5cf97fcfc06aefe5de11e2fe87e73e9feae2e2494c7cc72c7365fc0bfb24814c388af9c8af86f9c9fcff0cf017aa81b07acee22447287cfe2241c46a442f02e870de10a8b4721642209a61560981319306e2d47e435ed1326a0258488937b784c6431e100353027017e3f4b9f2ff9f80d5dfcbbc5fc5fd0fce7d3fd5c5c49298f98e58e6cbf817f64902987115f38c3b681f8f6fdfd58e3f1ff823cf7be7be7bc3ddfc863b3fd0e8d860ff8f36cf365f7b57d9f7d7e92d69eb58a2d7c39d91ef23253ebdfb755bd9ee8f747bc7b92e0b80ff51fa4ed4675775719661d4ff0cdc9715c8f7d844517be4db425fa9fa6fc92efb3f25d92e10fce4be79ca42b02c1d994f1207452f8e892e497cfd8a46b15a2b1767e293df258e33f78f67f8fe38f3f8fe3f07de8c91705cf638ae2f297229237909ee48748f1785d365cad07192201500ba4cb53ad6558e191ec8847b3e67ccf332c9b1cb09267da3e4eb03337997daab3cfa9330493927989cf5c4fe6fd96add8963e5843cf4be4be4bc96659966e592c0b0f4fe4be4be75a56af79c97d72c9692cac5079f2cedb4d574fb3fbc7871e8fa7088443f400160c2451a1101726349a1fd17f5dced08ec8e0fe08e9a2d368a4946fe481180cd4e8b692b7e5f2cb0c3e7273f0418c86aef1149e3e0077daeaf391e73c30cb1cf5f060832d423d1fbf33d07146783df86479fc9fe6cdc2cec6dbdd88581804e6c04e9ca8bcad5cfecc9e1c48d898c46046fc3f77fde3f42fd7e67f9f8e319c607fa8c8ef919f881000003fcfe0a7afc911bfa3e1f441804015c87226bb78183852822848790232022222c069d7930a78ce9dca5f27cbeccd983be898671ce79c5981f1f685c4609903259c1baf423e59d4e30cc919338a0e9c53cce27dd4be9f2f661ecc3bf1319ce70fce5983e7d89972311959c370fce6d23eb3a99903119464cc24e4a705902e4c53c7c7cff5e394c3d31fa4c7e5f0fafc4e71b10a8140f63efd1937edf0ff440f51285653a24b97a78f8f9febc72987a63f498fcbe1f5f97889e0f63efc1ee9174ea76f87faf0653c9e2b3dd125c78e5cde8d0524105012800e326e50a17d17df09d7850e1ddb689853c674ee52f93e5f666cc1df44cb3ae703e3ed0b88c66ebd0a9afc627c24e6a4c4102e53c19f0ef52f9f97c67633877d4c8cfa678fb5c585e31bd9ee4ab4cfdff8225e2f15cf722439f2629e3e3e7faf1ca61e98fd263f2f8fd7e2738d88540a07b1f7e8c9bf6f87fa207a8942b29d125cba9e3e3e7faf1ca61e98fd263f2f8fd7e2738d884f0a07b1f7e1325fdfb7c3fd103d44a1594e896e3c72e6f468292082821400719372850be8bef84ebc2870eaa53))) (d 77 (wjQ 0x282c2e55c2b22285ba081f968fdf1a0cd8767661598400d38e10805a78026d9c1710be3bc8c69a8edd3b130fce8fe6186780f67c74c433858eaf11f8844b3c7862247e747f30c33c07b3ed8840ff41e7578610571e4278de3f3a3f88619e03f3ed8841fe83c8fc3b86378f213c67791e22961857cfd2b489fab3ac077ba46900ca91a42b1206feb06018325ea922073f16f1fe053bac582c4585713e2f9a1287e8bf5d9d4236460fc11a61636142517e6460404d4d16a41be5e58c21e6de7c88c890abb889915f6a19ab00203bdad5cc8e670855f00021191cea6f9d22219c1d502889e767c9793ef1fc71fcf6ecff10403e8b9d34d0bc2ebb3fc7f27cc50997be1dc4728c474d5ecf8da4e23e229c691a38900434dae880809453cc3f8a68cdda8e242827d4c30f1261ff002c2281381ce21621619604e01651609004239600280284e0b205211c1482b26961e2216082902d1608a90dca3c47d357ecfe36e4e38f8e29f1b91e1175173d176390610f4dafa385415253e363f9a9e94fddba38e55254cc5985e4ae7f7f38b366cbfc7ec0003eef2f188205762122ffc41131b4c231040844855139c4ae566129c83109a138a627680204380ac04135e2a3c2a947f008784833fbabefad89a1010f97a8058b9f993c1c608382402e4231) (d 12 (wjQ 0xb07b08b956cae9d8987ee4df9e3c16631f81f9e72131fe9c1a7103c2015e42b9ce7e364bf3f28c63b3b2d10283d93d303640e4301578615cdffb137c78e4443e0767239f8e7ca86202b1d08e6b9142c69a8e972ad9043e917f7c8dfcf1e3c3fc78db8799f26e7fc00053647eefc81f839094986a05eea44f25fe71fbcf3c7f3dc730fc31bbfc000ff6585f77c307c208284c3502e6ba12ce19a04c5c84d59a334148dc0b8170638297c224c0d0540091848244108cbd00e2038079842254cfba98ea491c3026d603fce2239a5ea73907a63a6690216da2724d21f2493d625137e0e629298fc6674fa7988632fdd823008b883a82d3f67c97a2ce7819584114110113f33e47a4b222d439301e4740da3f03b96f2df4f396b978fc7e7ef37878e84401fcd0881e0ef93d4ecf1fa3c5e2f17abceb7a7fcbe8234af39d0fcfe31cbf898f931f7efe6fe0562e9829837c698298a3c0937133a7f3a713f13f631f74e8be2e6ae642dfd3cc7d18fc18e53a6b4d13e798d7c6135a30a8f3cc3ce3cc3ce202773c63f5289449c3e9427b5e43eb82b4bcc94e32770b8f9762870b727e67903942d217c180cbe00279ed9fc8f4933c8239468b047213de731176f3077633033c8b34820668705202e53df7db9ee3ce3d0fb8bc520c7a82504f25787814a061243618817ba26cfdfce94fb3c09efa1a3881e714e0044c8ba0d77180183d0d90ca4b8f773a669af4e06d7e1238822c87330e022c8d44b8c5030b4448304d4d07005e7386695f4e04ef82d1104398ce011248a19dc620183a1a418268703602e443c5e497d9e9c1f5472d26fe0009e5babe71ebb72221f9e8720a1342e1b01774e4f9f9c79f0175c8ec89cff81023447ef44971f9c495e9210ca478a28a6f318e088238089a7f1a39c2a097d233a4085121ee9e4d1a547f84671e0a408e4288fecdd599d95eadc268fe3d) (wjQ 0x28a61e2c2e55b276261fd6fd5e75c71cdf1ec9f4bb4944800db5e47b07e7a4823c2242b0d6b3febbe57196186d9a279c51082190d150d03e7a200610ae885e79f7ebdf71cdad8d8d9b473e25bdd9a952da7a9749750fa86f9ea544ce4e14448d2441abe6b74ec4cff6c9cfd713963ec0ff3b263c45924e69909df1e285b8821e2440ab13a1d5578913f9e74a7478cf02f7c0d40476492c8891ac319c404015c890c45fbb132f9dc9c3d7f0e3dc0befb0e46e78a1281078be343b8c43ab57e4408f45251587d53cbe77270f5fc38f702fbec391b9e2849041e2f8c391bc621d5abf22047a2928ac40a7e4d1e9b485e11e767b0dafa43623fb016c4000311d04aa41501c55ee20401015c22215472c2e55b2762611fae3eb1c23c4708e11db1f9fe51e9bd16aca098337a7f47b0fd08f9c5ab081e698b2b11e9fff5bf539d71c73747a27de4908a26c8e4e1c3c0f20fce4804794084708734ddfadf57358c66f1e93dca45a74ba71e0f41f3a43e111a42d66e6b74ec4c27cf4bfa2e39f027cfc5980e253c93217236c116f005808471721a52f9fcf45d3d35c7c173c5c37bc02eb804d943d481774629a9e29b821f2088cc5071121c1140b88ff79a9ce9314e81f5f0154031ac48932324eb08703f0208e6486949eeefcfa35bafac96604381cee412ca04c06d299fdc4087200815c34a3e585cab64459f67476f60e668b198cc7ae173785c2e573f94fb09407e68e10b9b847a03cd0b79e1282cc9a05056285171e37ba8dbb2cd1fa34dd8f53a74d951fa8ec69372ea3d06a7b2ab4a140a411b90f90fdd17cf47ecf92e39f02f9f8b1220fa390e85c9b6088f4f220ba0108e5c87031cf25fe71f876f3c7f3dc730fc31bbfc000ff758f77c307c208284c3502e6b7cec4c7f267e7f8698639db1b057c84cb4fe423b20e32520150171e7f4a3f7e868863b326c9081fe4f9a4c10cd903c20af90b287bfa51fbf434431d99364840ff27cf3619b20786fc85341cf933cfc10055c57139a7d3e4189feec4c31fcfb870e5c3863000800302fe2ccdf257fc1d253e15cf71eb26377ddefa5c2bc570ae1bdb92608de7d2a543c9f0ac83a43882d0fa768715e50a1f4a95905132778e98efdefae1f1e1e2f7d2e795479f45e97169e79dae3e047d09196828490e07c05cf1fc7ef864385c0e064eff6e33cdce647297f839cfe441ca6a443402e4245)))) (wjQ 0x2f888fa479b000784cc42743b12f8fc41bb5e119fc774cefe31f81fbd193507b8f0b71f9d0980097095da3f661709a1ba879fa374a71e3f02f783261563c2d4a726228bc10ccc1fb30b85d0ced39410e30c0f3b1379311fd30d5ae330e98c1af7067c9b2502a14788d710cf68db80f55655587755de4c47f4c356b8cc3a6306bdc19f26c940a051e233ccfa7b46dc07aab2aac3cb3e3a1391b6da39048a2648ecba1e491408c27793e9147a2a28ae103352a1c8177e13f9bb5a7be5ff97468ba14c468908c82260fa3e9010570c2cb8f351711073fedbfc279981fea6735f13c0cca753030183e330f88d3c478353a8c84f5313118de0f53889363dfed7e3cfcc0fe8ccd7dd08e8c08083c6c3c8c8d6d4d1d1dc8c48893cfc3a25f8384b5d58321588060095872d76267479bdc5f86f3704dd5cee8e3219e24e4a280415c0e3724b5d8ece2f829a090aeb110ebff479bdc5f86f3704dd5cee8e3219e24e4a220415c0e371b83daec76717c14d048575888b51fa3dbdcbf0bcf05bae7d1d909e29cf1408b871e9fdbb387e224aec436aee723bc75e9777b0988ce34020f8bca00b451e0e3051c15817223e1a4f1c7836613c826744a0080047d03d1f09067d40e138008819c8f9d891d791f88335bc51ecc6ec6b6dc210449a4952622ef06eaa384d26bccda1542c20059b35824e49fe854202486c4c02e25))))))))))) h (by decide +kernel)
theorem uCl5 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39:ℤ}
 (r0:weu x23 x12)
 (r1:wdV x23 x12)
 (r2:wdf x24 x12)
 (r3:wuj x24 x36 x23)
 (r4:wqZ x24 x12 x36 x23)
 (r5:0<=x26)
 (r6:wiO x26 x36 x12 x10)
 (r7:bZx x26 x36 x12 x10)
 (r8:weu x26 x18)
 (r9:wdV x26 x18)
 (r10:zfW x27 x23)
 (r11:wvy x27 x23 x10 x21)
 (r12:zbD x27 x23 x10 x21)
 (r13:wdH x28 x10)
 (r14:wdH x28 x27)
 (r15:wqK x28 x10 x27)
 (r16:0<=x29+x20+x5)
 (r17:woR x29 x39 x4 x20 x5)
 (r18:0<=x30+x0+4*x5)
 (r19:zbz x30 x34 x39 x0 x5)
 (r20:wpJ x19 x31)
 (r21:wqA x19 x31)
 (r22:wpJ x20 x32)
 (r23:wqA x20 x32)
 (r24:0<=x25)
 (r25:wiO x25 x36 x12 x21)
 (r26:bZx x25 x36 x12 x21)
 (r27:weu x25 x13)
 (r28:wdV x25 x13)
 (r29:wwy x4 x5 x14)
 (r30:woy x4 x5 x15)
 (r31:zTw x4 x5 x15)
 (r32:we7 x20 x16)
 (r33:we7 x10 x17)
 (r34:web x10 x17)
 (r35:0<=x10)
 (r36:0<=x21)
 (r37:wnY x10 x21 x33 x37)
 (r38:wik x10 x21 x33 x37)
 (r39:weQ x36 x33 x19)
 (r40:wed x36 x33 x19)
 (r41:0<=x23)
 (r42:wdV x23 x36)
 (r43:wgw x12 x22)
 (r44:0<=x37)
 (r45:wgY x37)
 (r46:0<=x0)
 (r47:0<=1+(-1)*x0)
 (r48:0<=x39)
 (r49:who x33 x11 x0)
 (r50:wiS x33 x11 x0)
 (r51:weQ x3 x11 x20)
 (r52:wed x3 x11 x20)
 (r53:ww0 x36 x23 x12 x10 x4)
 (r54:wed x24 x10 x4)
 (r55:whN x33 x19 x10 x4 x18 x3)
 (r56:wdf x34 x28)
 (r57:wiF x34 x5)
 (r58:wkO x35 x29)
 (r59:zf2 x35 x30)
 (r60:0<=x19)
 (r61:0<=x20)
 (r62:wdH x37 x31)
 (r63:wdf x37 x31)
 (r64:wdH x0 x32)
 (r65:wdf x0 x32)
 (r66:0<=x5+x22)
 (r67:zHm x19 x23 x10 x3)
 (r68:0<=x38)
 (r69:wnn x7 x22 x10 x4)
 (r70:wqo x7 x22 x10 x4)
 (r71:wki x6 x33 x19 x5 x10 x4)
 (r72:wk9 x6 x33 x19 x5 x10 x4)
 (r73:wj1 x9 x33 x19 x38 x10 x4)
 (r74:wjW x7 x8)
 (r75:wh8 x7 x8)
 (r76:wfS x6 x9 x8)
 (r77:wfS x8 x6 x9)
 (r78:wdf x11 x1)
 (r79:0<=x1+x11)
 (r80:zB4 x19 x4 x13 x1)
 (r81:zfY x4 x5 x14)
 (r82:0<=(-8)*x15+x2)
 (r83:znE x1 x11 x19 x39 x20 x38)
 (r84:zsc x19 x39 x1 x11 x20 x38)
 (r85:wdV x20 x16)
 (r86:xJE x22 x35 x11 x17 x1 x5 x2)
 (r87:xiN x17 x11 x4)
 (r88:bZV x17)
 (r89:bZa x16)
 (r90:wyk x17 x4)
 (r91:woo x25 x13)
 (r92:(0<=-1+(-1)*x17+(-1)*x19+(-1)*x11+(-1)*x4+(-1)*x39\/0<=x17+x19+x11+x4+x39))
 (r93:zga x15)
 (r94:woo x26 x18)
 (r95:(0<=1+(-1)*x14+3*x15\/0<=-2+x14+(-3)*x15))
 (r96:(0<=1+x23+(-2)*x12+(-1)*x18+2*x15+x4\/0<=-2+(-1)*x23+2*x12+x18+(-2)*x15+(-1)*x4))
 (r97:zdd x3 x20)
 (r98:xQB x20 x4 x1 x38)
 (r99:(0<=x16+(-1)*x14+2*x15\/0<=-1+(-1)*x16+x14+(-2)*x15))
 (r100:zsL x14 x15)
 (r101:(0<=-1+x24+x12+(-1)*x30+x5+x10+(-1)*x33+(-1)*x37+x22+(-1)*x4+(-1)*x14+4*x15+3*x35\/0<=(-1)*x24+(-1)*x12+x30+(-1)*x5+(-1)*x10+x33+x37+(-1)*x22+x4+x14+(-4)*x15+(-3)*x35))
 (r102:(0<=-2+x4+x14+x10+(-1)*x33+(-1)*x11+(-1)*x15+(-1)*x3\/0<=1+(-1)*x4+(-1)*x14+(-1)*x10+x33+x11+x15+x3))
 (r103:(0<=-1+2*x14+(-1)*x11+(-1)*x15+(-1)*x3\/0<=(-2)*x14+x11+x15+x3))
 (r104:(0<=(-1)*x0+(-1)*x5+(-1)*x11+(-1)*x20+x35+2*x39+(-1)*x15+(-2)*x23+x14\/0<=-1+x0+x5+x11+x20+(-1)*x35+(-2)*x39+x15+2*x23+(-1)*x14))
 (r105:(0<=-1+x23+(-1)*x12+x36+(-2)*x10+(-2)*x18+(-1)*x11+(-2)*x3+(-1)*x16\/0<=(-1)*x23+x12+(-1)*x36+2*x10+2*x18+x11+2*x3+x16))
 (r106:bZPL x3 x20 x14)
 (r107:(0<=-1+x36+(-1)*x12+(-1)*x18+(-1)*x13+(-1)*x33+(-1)*x11+(-1)*x20+(-1)*x16+(-1)*x15+x14\/0<=(-1)*x36+x12+x18+x13+x33+x11+x20+x16+x15+(-1)*x14))
 (r108:(0<=2*x4+2*x5+4*x14+2*x10+(-1)*x17+(-1)*x3+x11+x20+x0+x7+3*x15\/0<=-1+(-2)*x4+(-2)*x5+(-4)*x14+(-2)*x10+x17+x3+(-1)*x11+(-1)*x20+(-1)*x0+(-1)*x7+(-3)*x15))
 (r109:zeo x12 x3)
 (r110:(0<=x24+(-1)*x36+x3+x10+x18\/0<=-1+(-1)*x24+x36+(-1)*x3+(-1)*x10+(-1)*x18))
 (r111:(0<=x23+(-3)*x12+x36+(-1)*x10+(-2)*x18+(-1)*x11+(-1)*x16\/0<=-1+(-1)*x23+3*x12+(-1)*x36+x10+2*x18+x11+x16))
 (r112:(0<=-1+x24+(-1)*x36+x10+(-1)*x17+(-1)*x33+x19+x20+x15+(-1)*x16\/0<=(-1)*x24+x36+(-1)*x10+x17+x33+(-1)*x19+(-1)*x20+(-1)*x15+x16))
 (r113:(0<=-1+x24+(-1)*x36+x10+(-1)*x33+x19+x20+x15+(-1)*x16\/0<=(-1)*x24+x36+(-1)*x10+x33+(-1)*x19+(-1)*x20+(-1)*x15+x16))
 : False := by
 have r:present (jYZ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39) VJO:=⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨r15,r16⟩⟩,⟨⟨r17,r18⟩,⟨r19,r20⟩⟩⟩,⟨⟨r21,⟨r22,r23⟩⟩,⟨⟨r24,r25⟩,⟨r26,r27⟩⟩⟩⟩⟩,⟨⟨⟨⟨r28,⟨r29,r30⟩⟩,⟨⟨r31,r32⟩,⟨r33,r34⟩⟩⟩,⟨⟨r35,⟨r36,r37⟩⟩,⟨⟨r38,r39⟩,⟨r40,r41⟩⟩⟩⟩,⟨⟨⟨r42,⟨r43,r44⟩⟩,⟨⟨r45,r46⟩,⟨r47,r48⟩⟩⟩,⟨⟨⟨r49,r50⟩,⟨r51,r52⟩⟩,⟨⟨r53,r54⟩,⟨r55,r56⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r57,⟨r58,r59⟩⟩,⟨⟨r60,r61⟩,⟨r62,r63⟩⟩⟩,⟨⟨r64,⟨r65,r66⟩⟩,⟨⟨r67,r68⟩,⟨r69,r70⟩⟩⟩⟩,⟨⟨⟨r71,⟨r72,r73⟩⟩,⟨⟨r74,r75⟩,⟨r76,r77⟩⟩⟩,⟨⟨r78,⟨r79,r80⟩⟩,⟨⟨r81,r82⟩,⟨r83,r84⟩⟩⟩⟩⟩,⟨⟨⟨⟨r85,⟨r86,r87⟩⟩,⟨⟨r88,r89⟩,⟨r90,r91⟩⟩⟩,⟨⟨r92,⟨r93,r94⟩⟩,⟨⟨r95,r96⟩,⟨r97,r98⟩⟩⟩⟩,⟨⟨⟨r99,⟨r100,r101⟩⟩,⟨⟨r102,r103⟩,⟨r104,r105⟩⟩⟩,⟨⟨⟨r106,r107⟩,⟨r108,r109⟩⟩,⟨⟨r110,r111⟩,⟨r112,r113⟩⟩⟩⟩⟩⟩⟩
 exact (wyU 87 uCql (wyU 76 uCqm uCqn)) (load r)
private def u5C : RArray Formula := (b 58 (b 29 (b 14 (b 7 (b 3 jVmX (b 5 (b 4 (l (q (VJe~jVR))) (l (o VVb (q (jVf~whJ~jVU))))) (b 6 zfM (l (q (jVV~whJ~jVI~jVB)))))) (b 10 (b 8 (l (o zl9 (q (jVs~wgN~jVN~jVD)))) jVzG) (b 12 jVzH jVzI))) (b 21 (b 17 (b 15 Vmc (b 16 (l jVmY) (l (q (a (jVd~wgH) (v 4)))))) (b 19 (b 18 (l (q jVmZ)) (l (o (q (jVw~wip~jVY)) jVma))) (b 20 (l (q (a (jVa~jV4) (m 4 wgH)))) (l (q jVmb))))) (b 25 (b 23 (b 22 (l (o (q (jVy~jV0~Fbk)) jVmc)) (l (o xF2 zpw))) (b 24 wvA (l (q (jVv~whJ~jVI~jVW))))) (b 27 (b 26 (l (o zf5 (q (jV9~wgN~jVN~jVx)))) FCd) (b 28 VHy (l jVmd)))))) (b 43 (b 36 (b 32 (b 30 (l jVme) (b 31 (l jVmf) (l (q XmE)))) (b 34 (b 33 XiJ VRl) (b 35 qHq zfR))) (b 39 (b 37 (l (q (Xm3~zQ5~whF))) (b 38 (l (q (jVD~jVx~zuN~wgG))) (l (q (wgN~jV5~wj6))))) (b 41 (b 40 (l (q (jUt~wj7))) wv8) (b 42 (l (q VMz)) FH2)))) (b 50 (b 46 (b 44 zP0 (b 45 FGl wmc)) (b 48 (b 47 ws5 qg9) (b 49 (l (q (jV3~wf1~jVj))) (l (q (a (jV5~wgh) (v 0))))))) (b 54 (b 52 (b 51 (l (q jVmg)) (l jVmh)) (b 53 (l jVmi) (l (q (a (a (a (jV5~jVi~jVB) (v 4)) jVZ) (v 3)))))) (b 56 (b 55 (l (q (jV0~jVz))) (l jVl7)) (b 57 (l (q (zTL~zh7))) (l (o zRt (q (whp~jVd)))))))))) (b 87 (b 72 (b 65 (b 61 (b 59 (l (o zRt (q (qJn~jVa)))) (b 60 wss ww3)) (b 63 (b 62 (l jVi1) (l jVmj)) (b 64 (l (o zts jVzJ)) zD1))) (b 68 (b 66 (l (q (wmT~wi5~jVb~wgg~wtN))) (b 67 (l (q (a (a (a (a (k 4) wiD) jVO) wfP) wur))) (l (q (a (a (a (a (a (v 6) jV5) wj6) jVE) jVB) wkl))))) (b 70 (b 69 (l (q (a (a (a (jVQ~jV3~wj7) (v 5)) jVD) wi6))) (l (q (a (a (a (a (a (v 9) jV5) jVi) whr) jVB) (v 4))))) (b 71 (l (q (jVC~jV3~jVh~wfR~jVD~jVY))) xDb)))) (b 79 (b 75 (b 73 jDI (b 74 (l jXc) xNy)) (b 77 (b 76 (l Vsn) xt6) (b 78 xqE xsZ))) (b 83 (b 81 (b 80 (l (q jVmk)) (l jVml)) (b 82 (l jVmm) (l (o (q (qUJ~wj6~qdR)) (q (qUJ~wlS~zQu)))))) (b 85 (b 84 (l (o (q (wj7~qfz~jVe~jVG)) (q (jVh~wgH~jVl~whr)))) (l (o (q (woT~zhT~jVe~jVG)) (q (jVS~wfR~jVi~wip))))) (b 86 (l (q XnO)) (l (q (Xdd~wf0~jVJ~wjq~jVe~wkw~jVH)))))))) (b 101 (b 94 (b 90 (b 88 qzX (b 89 (l (o (q (jVG~jVe~jVM)) (q (a (a zwu (v 1)) jVo)))) (l (o (q jVM) (q qdh))))) (b 92 (b 91 zC6 (l (o (q (jPK~jVI)) (q (jzg~jVN))))) (b 93 jVmn (l (o (q (zHs~jVx~jV3~wgG)) (q (Xm3~jV5~whF))))))) (b 97 (b 95 (l VRP) (b 96 jVmo (l (o (q (jVy~jVj~wkw~Vw9~wgH~jVR)) (q (a (a (a (a (a qNr (v 0)) wlU) jt2) wip) jVU)))))) (b 99 (b 98 (l (o (q (jVE~wgH~jVR)) (q (zEw~wip~jVU)))) (l (o (q (jVq~whX)) (q (qp4~wiq))))) (b 100 (l (o (q (a (zTe~jVE~jVk~jVJ~jVi) (v 4))) (q (a (a (a (a (a jVI (v 5)) jVL) jVG) jVh) jVY)))) (l VQa))))) (b 108 (b 104 (b 102 (l (o (q (xtM~jVJ)) (q (wgG~jVG)))) (b 103 (l (o (q (jVR~jVc~wgH~jVG~jVq~zJb~jVO)) (q (qeG~jVr~wip~jVJ~jVK~zAd~jVb)))) (l (o (q (a (a (a (a (a (a (jVc~jVI) (v 5)) zu6) jVT) (v 1)) jVi) wip)) (q (qgz~jVN~jVE~zxj~jVg~jVe~jVh~wgH)))))) (b 106 (b 105 zh3 (l (o (q (a (a (a (a (a (VkD~qc8~jVO~wiD~jVD~wi6) (v 6)) jVi) jVe) whX) Vw9)) (q (a (a (a (FVV~zI9~jVb~wi5~jVB~wkl~jVQ~jVh) (v 1)) wiq) jt2))))) (b 107 (l (o (q (jTC~jVK~jVI~zJb)) (q (FdC~jVq~jVN~zAd)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (k 3) jV3) wf1) qc8) jVO) jVF) jVD) wi6) wuD) zu6) zsr)) (q (a (a (a (a (a (a (wmT~jV5~wgh~zI9~jVb) (v 7)) jVB) wkl) wph) zxj) zsQ))))))) (b 112 (b 110 (b 109 (l (o (q (jVD~wkN~jV5~jVM~jVr)) (q (zss~wjq~jV3~jVo~jVc)))) (l (o (q (a (a (a (a (a (a (qUS~jVJ~qc8) (v 7)) jVB) wkl) wuD) zu6) zsr)) (q (jV5~jVG~zI9~jVF~jVD~wi6~wph~zxj~zsQ))))) (b 111 (l (o (q (a (a (a (a (a (a (a (XaO~wfP~wgF~zQ5~wgh) (v 0)) whD) jVE) jVF) wi6) jVi) jVM)) (q (a (a (a (a (a (Xnx~wgg~wgT~zuN~wf1~jVj~wj3) (v 5)) (v 7)) wkl) jVh) jVo)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 4) jVl) jVc) jVD) jVg) wgF) jVj) jV5) jVE) wfR) jVF) wi6) wj6) jVe) zJb)) (q (a (a (a (a (a (a (a (a (a (wpB~jVS~jVr~jVB~jVT~wgT) (v 0)) jV3) (v 5)) whr) (v 7)) wkl) wj7) (v 1)) zAd)))))) (b 114 (b 113 (l (o (q (a (a (a (a (a (jV9~jVx~jV3~jVG~jVS~wfR) (v 4)) jVe) qNg) whX) wf0)) (q (a (a (a (a (xrW~jVW~jV5~jVJ~jVl~whr~jVY) (v 1)) qpT) wiq) whp)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 4) qe4) wgT) jV9) jVx) qw5) zCy) wiA) woT) wiR) jVD) jVg) wgh) jVP) jVO) wiD) jVe) jVM) zhT)) (q (a (a (a (a (a (a (wpB~qFG~wgF~jVv~jVW~qei~zh7~wiI~wlS~wjk~jVB~jVT~wf1) (v 3)) jVb) wi5) (v 1)) jVo) zQu))))) (b 115 (l (o (q (qp4~jVi~jVI~jVj~jVP)) (q (a (a (jVq~jVh~jVN) (v 0)) (v 3))))) (l (o (q (a (a (a (a (a (a (wgF~jVb~jVP~jVG) (v 0)) jVD) jV5) jVE) jVq) jVo)) (q (a (a (a (a (a (a (a (a (FkC~jVO) (v 3)) jVJ) jVj) jVB) jV3) (v 5)) jVK) jVM)))))))))))
private def wgU:=tree85 d (rL8 [zqW,zoj,zcK,zlg,zyc,zqj,zpR,znV,zod,zvm,zdV,zuB,zkR,zmb,zhf,zwJ,zzy,zuu,ztw,zna,zpp,ztk,zr7,zwb,zpy,zsf,zxb,zp1,zkC,zsC,wvu,zni,zwA,zs0] zqW).get (rL8 [(uL9),(uB),(uE),(uS),(uJr),(uA9),(uAu),(uU),(uZ6),(uJp),(uCG),((fun t=>jU (t%268435456) (t >>> 28))),(uGL),(uBj),(uHV),(uI6),(uU5),(uJG),(uFk),(uOX),(uFX),(uKF),(uHC),(uJh),(uFj),(uCY),(uDt),(uNB),(uRO),(uAU),(uVO),(uMQ),(uCy),(uHi),(uDq),(uEw),(uDo),(uPn),(uE2),(s 4 9 18),(uFS),(uBh),(uAZ),(uHy),(uV1),(uZ9),(uIb),(uSR),(uCH),(uS1),(uP8),(uNt),(uBr),(uZQ),(uC6),(uHh),(uCj),(uEO),(uDO),(uDu),(uGD),(uBK),(uAt),(uJa),(uIF),(uQZ),(uJ3),(uRc),(uNz),(uEP),(uTj),(uVW),(uBB),(uBs)] (uL9)).get (uL9) 7 6 7
private theorem uCqo {c:Context} (h:known c (follow u5C.get 74 false)) : False :=
 Gap74.udq (d 57 (wgU 0x15d6570117c53e7c09848a61dc1273020a80e2b7c221a120a020d) (d 87 zqW (d 94 (uB 0x50d0497) (d 58 (d 89 zpR (d 92 zcK znV)) (d 93 (uE 0xb047404062) (d 88 (wgU 0x543d7d88fd1d493058303fe7a3f26691c1a7fa38c8f44123c80d0529a0b0882f2680fe9002d102b34ae1443430230bf6c7fe27d33e1c0cda7069fe8e3a7832cbc80d051ba82bda87f8168a95c4f2124342e210be4924f22f93333834b1b0b3178b37fa206790239a38ba38b8995c8015e1a96f717fc57e99273c93849c2fed8bf7ef093c14e14f244d09c28141e53dfc9be4afa6f97c927ae40d29d2894662a95e13f67d5f398f19d7ce7d24189897488f8a69e82201f07d0202be1914e303f8a1cd163916f8b8601f644813e2503014315dee0a922ce1813e7e73471a1e3c601ec10030fa17f2bb781420ce0e23522168bf24ff4f8fc8d06723815c95e0572f12bc0ae4e257d011c6421bb5c6e234fb015e1f0fe59716c30ffc17a83c381a191841f7d1cfc068293c13fd83fc0b45e288f62124342a1d8beffc9f59f0e066e06797be8e3e068034146ea0af6a3fc0b454ae4f21b12e311fc27f99ce9867023e899c73f46053c290a608c8c89402874c5ea1e127f0f0b31ceae8c0ca94228ce2891e6a12321f8278139b3813bb9cc19e2ae688272e0b9ac2e4f3e7822be0e445261d0bfe97ca11d144810e852b80a10f3124ff4f8fc8d06723815c8ae362f12bc0ae4e257d011c6421bb5c6e234fb015e1e8feff4f8fc8d06723815c8ae3622b92bc0ae4e257d011c6421bb5c6e234fb015e1f0ff24ff4f8fc8d06723815c95e362f12bc0ae4e257d011c6421bb5c6e234fb015e1e8feff4f8fc8d06723815c95e3622b92bc0ae4e257d011c6421bb5c6e234fb015e1f0fe213054042208021880310b80b8ee3e2c7c0c4c0c1cf3c6182e2a0a205160f8be10767e5a32a0ed1785c1765e8526c92023c0950224797c21c9ae2198de1a62305a3d31247e5a32e0dc3160cf833ea08b30e28ba3b5f20109157e21686f8184fc4948b87c51c046ee160952e32d342e50fc20a2451e130be5f479f8884cca132704f52c0a6b05908160459aa4cef0aa8ea3bcd0e5521d8cf3e27e1704c9314c13f339c66001e101cee85783ac0278802028ae210504281e8bffc50e4dd387fbc38ff1e8c78f26284fb93278d1789742411593a1a0ae584b486210890bc1d8e34d1c7ea7e413650722f1139568154b3f9b08a848ce1c09f2487f788dc3a9c2f1c65b147b2c522c341590e8a32aba16e2bb21a08f25611252e4042108980907f247e5a32e0dc31e0cf833ea08b30e28ba3b5f20109157e21686f485984fc523a3bf0bcb2768c67de1c7f8f463c7974488bb9278c9ba66edc11724c0d39ba1f05e4a69f04f13367133f39f8c33cdcc844598cc262719a2c4e8f3fcf04521115e621f04e3f9471fc75c37c3e71e3e0fcc0fae513e5e993c71792f0a11593a1a83e4253) (d 21 (d 92 zcK (d 22 (d 90 zhf (d 83 (d 97 (wgU 0x149303c30488b25f5fc434c70c31fd71fc9af6d905da869e6aa7144fce002d0415f21aa6e44debe887c446e3e074e4e3f522258444ece86213a5f243e6f478c902c619e59e8f9cc2172c71d31cd79e2842be21723e8325f6f8b3482cc63f58fc9bee3c417d6739d67215e70b8df21724e7a3c312df37a3c6481630cf0d32c8f27b085cb1591cd79e28488ae1723e7cde8f192058c34d32c8f27b085cb1591cd79e28488ae16a2f24f9bd1e3240b18678e19e8f9cc2172c71d31cd79e2842be217a1e83247dbe3cd20b318f525d4ba59e20beb314aa30f5e70b8dd21720e7a317d643d349d3eba070f8609c71f0b040beb2878f9320ac1710660c2252e1a0be9a4e9f5d0387c304e38f858205f5943c9c950560b87e161fe3c31d5fc8980f6807a0b7a619e23ed25510f088c0c22faa92ce0e234321c0befc45864c5bc79820fb45851e0c1ee103c64ce389fac98b061d4e0892fa0f875365d9ff320109516abd172190df9c713f593160c3a9c1125f41f02f68bb3fe640212a2d57ae2188df0eb70c8e4a80466240444c880c1de1a3d64103b1363f4ff930f4c26063d3ac088458a4d264a3385d020a0f4cbc417308e17050de2a72239ce5f89fd3ff31079bc1e027e9fe0321904f4f2789c7e873317c6b4180700ec13d0672219be10679bf5a6598f83c0f63ce6105a7e7867af8a107f962159afe6e73f22f0276e027567e9e1e7e24f68484e4e2270e8ee6ebe8a8487ee4621e99f6410bc9a7f3ff70fe3813e986e14504f75ce20f98032d183f979172b0c3613c0fa1232534228bebc9b7e9fce1ee1c0de3daf02856a74e4c991ac61ee5e22e28c18deaa21c98e31c605e05e0ba0ffe5ee29711718acbfcb80202be1497e37) (wgU 0x130486559395d2609848240e0a724fe2989a6a732e42c591dd5216afe8c9cde931080c08153a70e7da1f92224536409125e208055739dd120a334381f0bf4925133d7e42918421fac3f135cda3ea4c72a8c427b350f2162ef137afa21f111b8f81cdc7e4e48a52c222767434a1425e1189657c3d3fcee197465c7974b72e2663e67c127064d0dcdf4c8a217adeb9f9d0686076973132cf88e540892ee6e5c3a0a1252c160bf78efca01803698678882040c008218008d278de1021514f2e388de1a209e602460a701388f9ca1814f0727293b81bcc8420a1aacf7d89643c30aaa29a5714606ff32086808d2921272c882482330822328422d49e8de25421babf004290484042685288826a60820d2ae1b256448c9bf4b97d424d03d4a92e9fcacc39308422f316eef215a9e9ef41098123c5852e29f2d0f880ccd4c8ec8720a1252c168be49b60f94144914704f04f649f903a0208299d43e213a8e39f8408a1a99887c4e37271e11c9888ee863a0a1252c160be482d282c230150a0512a09c2e59522e0426c308796214a7f649255ef8d04241421383c49f42b0461510f2a20c3451e150be29)) (wgU 0x149303c48308a11f5fc3cd6318cbe4f18f3ede45ad09723cfc671e7e7007420fe87a1ab5ec27d7fc4f263e62626fc9e93d399023a9aa139b5938f3fce000372300403e743220b4f2431f5fc435c30c31fd71fc9af6d905da869e6aa7144fce002d0415f21aa6ff5fcc35c30c31fd71fc9af6d905da869e5aa6924fce002d0415f21aa6ef5f443e22371f03b138fcc48952c222767432a1325f243edf166b18c63f58fc9bee3c417d6739d67215e70b8df21724ebb243c303e6f478cb0c30cd25525c96c2172c61521cd79e2842ba21723ff37a3c658618678e19e8f9cc2172c71d31cd79e2842be21721efb7c79ac6318f525d4ba59e20beb314aa30f5e70b8dd216a0e3c30fafc598fc63369f01ee3c417ce32925926213e70b88564a17a4ec2bb31243c31f6f8b34b98c63f58fc9bee3c417d6739564942bce1710af21833e3e6f478c9718619e59e8f9cc2172c71d31cd79e2842be21723ff6f8b34b98c63f58fc9bee3c417d6739d67215e70b8df21724e3c30fafc59a3cc63369f01ee3c417ce32925926213e70b88564a1833e7d7e3cd1e6319b4f80f71e20be7194928928f3e70b88564a1824e3ebf1668f318cda7c07b8f105f38ca494992909f385c6e4a1824f2c3c31f37a3c64b8c30cf0d32c8f27b085cb1591cd79e28488ae1723f24b2313ed7c9e13cae1384e139ec33d34cb09e979f142e4e8f84ef24e98bbc7abcf0bc51593a0e3243e278be41f37a3c64b8c30cf0d32c8f27b085cb11a10d79e28fe16a2e303c7cde8f192e30c34d32c8f27b085cb1591cd79e28488ae16a2f07cde8f192e30c34d32c8f27b085cb11a10d79e28fe15b2e3d24b2c4fb5f2784f2b84e1384e9b3d34cb09e979f142e4e8f84ef24e98bbc7abcf0bc51593a2331fc17cc7a2f1648e2c2c2d2d2cac8bc97b2225b2b11695479e4a6002002be1db0e39))) (wgU 0x1657c3c30eaa2e2103c303f3f9d921c98707b43a222f48784782c78c975701720f9787a0c125341c8bee4fd3f4d187169f040ba34e0c7fcbe14101ff2e2143aefe7f3b243930e0f6874449e90f08f098f07a757017820da787a0c125341d0be1a3c30da10738e18b46dd3873e4c810264c5a7361cdabb00a081fb2e217b9efd6cd249686fccc2bdac25cac4eb1ba5fc1f594936ab297952af26a9548a6b23f8241235a49243eda4ba1062538288be2f11c638177a3f18f18c7b2f07a3e578208728a2b8f21638e32880e294b8e2741464608cf39bc80eb7e6b960bcb2766dc9b871ee3cfa24c8d59378c97824c99367e1819364c7cd19a1f36eca1d))) (wgU 0x58118965708fd7f521626b047569657042f11b1051b87d428a898bc487523152105252a1e8be12f91eae161505a2d8af0ae0aecae90425892d20373a840602043aa00487a88c2a220c9e47e1267c221f4f811ea5120934898c5c8eb62fb341044024bb15ee0743d89a21fc8f897d6570bd7eee6713c1797208f1348f47c9524f013c7a133fe12fd303c310b1d243fd1e4718e9a0ae45702b907c95e05720792bd4411f40bf05e42f3a07f6015e122352e230bf6d024970fa1221961807864ce9c10f0c79f0e242110acc7a5e1347f7f8e338986c264d32627d13f09f49f827d9c93f8e421180cb74993c4de2712293bcb9c042e3218fee9b22a46ef324470c383468c7833e0cf8f04408ed1b316674015e1445f1c49483d682ec714c438107e47e0132a88707f10b2126e863f8712e16c4e30ff8f238313434ff4742201a0a53416110bc9a07f48016882b34ae124342c1e0bf6c7fc4f05f13f0e1e0e02f6e4f743270b4706063f5bf93dc9898ae2721b96f706bf0c5c26f3263261367261aecd67e6a29612e08e72602402472e28e84638a846246326ae8e726424424ce2b43e123fe19c8e0c1c0d0d3fd1d088068294d7cc9143fa400b4fe12434281b0be5fc0cebf3382669826d380e7384e4184e3581c4211d319c8762c4765d4e0115e2042e391f4c481389491f98fc48ac49c8fe464919050014564e52e18c1e3fd1e4718e9a0ae4af01b915c95e05720792bd4411f40bf05e42f3a07f6015e122352e230be8441c2208021880310b80a40e1a8fa7f83b9f13f823c73b9747178af89bc8cb13cbc84aee0e8714c2105252a1e8bf697164102fefb04b89b82f552ec08bda11333e08315064cb978a1daf218adf7eee6713c17ae0b8bb5148f4ac94e5e218b8aa133fe3d4811f0fc8f19e1b0f83c0f67ce62e59438e786398f4f10f962173be3043f6f8fd5e173cb85cefd7abcf44009a2f1161bc68f5f3a2e103ed121c3eec3fb3e1fa9e139e4e1383ffa7a9e7c2005d13c3af362ef1e9f3c2e103fd321ebde10830404c74e54c7e0f81f63e7995e4520f3e1060a2f943f2e218bce3f22c668649e986788f62a48e0086102085f10e902153be20c406c07c0f417fc7dc615a18212fd6fe0e13422148be127249)))))))) h (by decide +kernel)
private theorem uCqp {c:Context} (h:known c (follow (follow u5C.get 74 true) 87 false)) : False :=
 Gap74.udq zqW h (by decide +kernel)
private theorem uCqq {c:Context} (h:known c (follow (follow (follow u5C.get 74 true) 87 true) 93 false)) : False :=
 Gap74.udq (uE 0xb047404062) h (by decide +kernel)
private theorem uCqr {c:Context} (h:known c (follow (follow (follow (follow u5C.get 74 true) 87 true) 93 true) 57 false)) : False :=
 Gap74.udq (d 89 zoj (d 92 zcK (d 95 (d 4 zlg zqj) zyc))) h (by decide +kernel)
private theorem uCqs {c:Context} (h:known c (follow (follow (follow (follow (follow u5C.get 74 true) 87 true) 93 true) 57 true) 94 false)) : False :=
 Gap74.udq (uB 0x50d0497) h (by decide +kernel)
private theorem uCqt {c:Context} (h:known c (follow (follow (follow (follow (follow (follow u5C.get 74 true) 87 true) 93 true) 57 true) 94 true) 98 false)) : False :=
 Gap74.udq (d 22 (d 90 zhf (d 18 (d 95 (d 4 zlg (uA6 0x84a0a10227ca1448508175c75111)) (uAZ 0x82482420212f24292421353021)) (d 4 (jU 5308944 0xfb9e583260c3bcf4c8ac321d9b5101) (d 25 (uEv 0x1f7e7a2c6986082fe7cd02084045074006dbc4) (uAu 0xfdf9f45c74e1c1837f3f3a1224500932247a102ddbc901))))) (d 4 (d 18 (d 25 (uFS 0x1f7b61a618687c13d12474c002c2a8ff24f37a449) (d 58 (jU 5315214 0xfabe1a618e7fcf549f893973a449) (d 21 (d 12 (uNj 0x3d5ce290850f01d041a440338043a80c229) (d 15 (uML 0xfd7434c31dff3082534c49d2f8a2ba449) (uA2 0x7d5cb1a618687c12085474c604e11904901420ae49))) (jU 5311122 0x7d53d89ccd09e028452208748a21404e03)))) (jU 5308943 0x3f583260c3bcf1c5915865db5101)) (d 58 (jU 5315215 0xfabe1a618e7fcf549f80132e74b1) (d 21 (d 15 (uFy 0xfd7434c31dff3082534c009a5f14574b1) (d 12 (d 25 (jU 5280410 0x7d5960e4c7072287454427933c10b86c0a202751f23d) (uVT 0x3f565c1e4c783cc687a569493e4cf8143d28da158c227ac7d485)) (uF7 0x1fd761d3871effcc91269d38252357ca9227f44861))) (d 25 (uHh 0x1f572c0f0703884fe7b2883f094c0190e4) (jU 6331028 0x7eae5c0f83c0f01c077f3eeb28fc338da13a1e41)))))) h (by decide +kernel)
private def wpk:=tree85 d (rL8 [zcK,zpR,znV,zhf,zpy,zeb,zpK,zdK,zsz,zpX,zvm,zdV,zsb,zmb,zxt,wxE,zxl,zi2,zqS,wy3,zjc,zni,zwe,zCD,zwI,zxb,zs1,zFx,znA,zA6,zwA,zsf,zuB,zkR,zAz,ztw,zlg,zna,ztk,zp1,wvu,zs0,zkC,zsC] zcK).get (rL8 [((fun t=>jU (t%268435456) (t >>> 28))),(uAd),(uDK),(uJY),(uCk),(uAf),(uGp),(uCj),(uWF),(uIw),(uMC),(uFT),(uIG),(uME),(uFS),(uYs),(uHC),(uE1),(uKh),(uFg),(uEw),(uO7),(uZv),(uBK),(uAD),(uB4),(uBi),(uAv),(uSw),(uGP),(uCQ),(uCy),(uBX),(uMb),(uIr),(uLL),(uAt),(uMH),(uEL),(uDp),(uJX),(uCG),(uCB),(uP5),(uFe),(uBQ),(uGD),(uOL),(uDu),(uGq),(uCH),(uFB),(uFZ),(uGn),(uSX),(uDM),(uEk),(uD3),(s 5 10 13),(uOv),(uAn),(uE0),(uKF),(uFk),(uGJ),(uLX),(uTm),(uIP),(uCr),(uF7),(uBq),(uA8),(uEM),(uMg),(uDD),(uOk),(uBW),(uVt),(uZx),(uH0),(uF4),(uRT),(uFG),(uLI),(uYo),(uDA),(uFo),(uHj),(uFJ),(uEF),(uFE),(uD1),(uHm),(uRE),(uXF),(uTH),(uK4),(uF5),(uJb),(uWV),(uaV),(uEP),(uQA),(uNx),(uBA),(uGN),(uHM),(uDt),(uAe),(uCR),(uS),(uGB),(uEZ),(uBs),(uJ0),(uHy),(uHk),(uVp),(uGO),(uC4),(uHn),(uGE),(uDP),(uDw),(uZz),(uLK),(uG9),(uCm),(uHr),(uE6),(uBC),(uTl),(uG3),(uET),(uZd),(uGw),(uC7),(uJl),(uCS),(uEb),(uNG),(uBB),(uDT),(uBn),(uJ1),(uDq),(uQZ),(uC6),(uHf),(uKl),(uGv),(uFC),(uEe),(uCa),(uH7),(uBI),(uN1),(uVS),(uK9),(uQF),(uEY),(ua2),(uIk),(uBz),(uVW),(uJo),(uE7),(uHs),(uQT),(uAu),(uIa),(uKz),(uSk),(uVU)] ((fun t=>jU (t%268435456) (t >>> 28)))).get ((fun t=>jU (t%268435456) (t >>> 28))) 7 6 8
private theorem uCqu {c:Context} (h:known c (follow (follow (follow (follow (follow (follow u5C.get 74 true) 87 true) 93 true) 57 true) 94 true) 98 true)) : False :=
 Gap74.udq (d 58 (d 92 zcK (d 89 zpR znV)) (d 12 (d 22 (d 90 zhf (d 92 zcK (d 83 (d 73 (wpk 0xa42a87ebf8f9c7f1c736cf907d3e7947d528927091e7e728c009c90c8178f08887ebf8f9c7f1c736cf907de3ca25f9e39449ad42e7e725ca41272686e09c92409dbe4c81f04105e06207c452e4e0fc2842f09766bb90c2d03e3d7c723e225e63e88e9cfcc478919f33b76212017b0b21fcec4e4f03d498b7e3f9f4e1212a9181fbbcb804e550b0079a2f8d04241421381154898d2409897830d14704c01c69be1410905017cc9c08aa44c69204c4bc1868a3c2900e0f) (wpk 0x59150411fabfccc2e97023cc40a8ff815447454508be124f051b4be523a814c23a17c87e3bd7e7fb13c0ba852c170b941087a2301f97846006c2e1542d1cf303c5fd7ef02f322e17a2e305f179e5e997ae923ed725e33cf1fd7a2e90a9d397a1f0df7f3f68689639608eb8fe4f936020ad9e4d8f0bc1709869f90c06b8f2ff47e9c2d14ac0beac145d5cbdcfcc090959cdc0c9c9c79d788b89281d3dc87c33dfebf68689607d608eb97e7c5c082b679363c2f05c261a7e43018f48543d983a4811a06579d97ebf899c7b1c70ddf27d3e4ca303ca01144faecdf6e5121902f252161fdef0fd4f09cf2709c1ffd3d4f4c9c002e89e2779b1778f77cc9e081fe990f85f8430f5747ae859ac079a18fb89e27a4858985f118854269c8c1b678986c2dc57e066ffcce099a609a1e719d130000021c931ec1311d8b11dab27f613880400fc720c44715e48f87e478cf0d0e3c8f60802e508d0863d3c50fe1408f1ecc1dca983d9efcf179c33c343ce199e337e84a382b228a27cf40449670c453921915f8dcdaf36fda1f3af13b9f6c27710f86fe2e8b972e8b7a8bd34eee83f0c683643e6e2799e5f3a75c10f3f40d053bda168570c851c9108dc01de7e65fd7795caa2838a8989bb79893a93171a50f480919f4b5e63cc0c6a8c8cad244313e39e9e3aec540724ea5e87b723e1c11b111a0ed808f05a4660c124381b80715247c3f23c6786871e47b085c70c468431e9e287f0a047950f48631219670b472f563d5933b15b00bcc46e1f279390ace84a25c67397bd0f97e5787e57c2e4782f6f04b9688e6f3e9f14572642e11e326479ba3fc8bc599858ba1c5f2c00015c44e1d9cdd8c9dac8080ae621a84f79ba3fc8bc599858ba1c5f2c00015c44e1d0c5cae64ed64040670d043fe3f0e3d6002e2d79b1e7042b08341fd7e4bc0bbe02e99f1e7c991bb447e23e231d2bc1c66a402d00eff23b01f81f4171bb8fde386ba2c98bfa8240202be102342618807901e24c6c2326e3e570f95c16d02c61abcb3fc6319ae01cd32e20b170ec90c03bb63cac3cac4604082af87e8c426b00a3f9001a43ac8541bf28cb32120d0206026a31092194140ce590f29a9851e0a455d58dc29faa952f0f895aa56206125361800768b97cae1f2b8a446830e87a94411c1d2bd55d800348102bb10c82f8abf1f1cf338b8e095fdb3c401020af883c15c21e477f9f0b3b0b4b8be5881195893c6238da9a1b0000d90100fcd03509e3f8eff21f1cf87662cda87e7104cb88dc046116afd8001e4081fb2221c047fe3df90f19e1b639ea1ec1015c45c6bea87e157f0711a140bc038f3f23c6786d8e79259842e25c662ca971420ae2c84e0fc7e458cf0db1cf24b3085c4b8cc591785f146f1642806e53)) (wpk 0x14995a054104865581b65fafe2671ec71c377c9f4f932cca01144faecdf6e5121882f251bdefecfda3d38f1e3dfa7a5e7887276849917068c1123053e714eded390ecb38bdf7e5fa2e07b1e0781ffcf93eea1d50c389f9f470183a88304d0b06e01e607823ef7dbec6b18c63f393c63df5c42cfa4f3f094a579c2e20fe8f4332bffdefebfc4678ff1e3df9fbe3cd1a727e4fd1b13f9ccba10087dd13a1b94f92fbef9bd1632c30c33cb3d1f39842ba3a260af3c509053f10bc539af7ebf8f9c7f1c736cf907de3ca25e9e29449ad22e7e725ca41272687009c7a4890ca3661b797faffaa3e3de3e3e1e8e8e5cebe6fe626e211e99fe7a6011a13faef1f1113f5151568f44e23fa7cbebf1e6b38c6ef393c88c1fab3d7c7803a10af2151579ef3f5fea3a1f38e38feb97e8fde4f926c8f479345184fe7209e8a2af90e887bfbdfd7f88cf1fe3c79b73e60fdf1e68cff93278d89fce65d0804564e87253e5bd7bedf166b18c61f8c4f5a3d3c788570ae9c170fc2928ef5efb7c59ac63189e27ad1e9e3c42b8574e0b87e1413f2115d02a08240e9efbedf8b85e4e170b85ff4eaf4cb9f8c63f2f1cb8b57e65e742b410dc9ba77dedf0e1726161617fa6ae9967c447cbccb8eaf997381498624bff7bf6fd474bce38efd7bc9f27cf93c14c120c2bf3e5c006fae43324ebdf7e5fa2e07a3e0781e07ff3e4fba875430e27e7d1c060ea20c1342e1c8071e92983ef7dbec697318c7eb1f937dc788569c9a5295e70b885790bc7f92070b7bf3ee7e3386796e19c338673de9e5de96eb3d333a33333431b2ea3f2f92cf9c6064cf0d0c7a424b908a847cb77e7b9f783396c330cc333dd39774b6b3a666899328469773e5c8d679c409338508f4087c4a22f3de7ebfd4747e71c71fd72fd1fbc9f24d91e8f268a309fce413d1455f21d10f1fdefebfc467a3f3c78f36e7cc1fbe3cd19ff264f1b13f9ccba1008ac9d0ec83840fbdf6f8b34b98c6fd771e2127c38f403c2bce1710036ac85e3fc7defafc8d1e631bf3dc788493c9e496e27ce1715a8942c1ee4237)))) (d 88 (d 21 (wpk 0xf61485b1f4f5783c699617cb840fd787d38a10575c8466bdfa90b6607a7bf48e88d213a1e97b9c1426a2c1d00f24481c3dc77f82f8b9dc2e6ff4110985a277358ac622db85f081da39cfe2774f28244666922219ff63bf8d0b3b0b37f402060d0766a2a302db0bc30eaa119fc1da790129790eccb8c07a3bf1847046fc0428b1c3f850c1611d4416390e2c85a69cd728e078cf0ce3ac30cf24f2085c4fc273f80a10571e42d30f2530e4de55e0182401c1147208116140d807240ef71dfe09e2e97397a0884c285f313b9ac563113dc2f850ed46473f89dd3ca05532910ccfbd8efe342d2ce5d00818217983b35151813d85e1875508cfe0ed3c8094bc87865c4ea50c61a672c24aa63ce78ff137078845d4af9e871a42d31e6b94703c699cf58619e488f39042e23e139fc05082b8f2171877ea42de8efe07c73e1cdfd71e7c99f2245789fc277e17f81542012b9390d0bf8fa3df82f02f05d30cf5c79f2623e79224bc4de1bcff04a8915cdc86c5dca6fc2f05d31783cc7ec9c09a597c8fc9c9aec24c04f4853e42f2de21) (d 15 (jU 7408148 0x5f8bc2e917287b1fa5e058388bc94d5d08bc03057) (d 72 (wpk 0x11cfd6cff862af58f0e0686797be8e84403414a6be65ea3fa400b454ae5721b1ffa4b892a7e26793241cf25e1070a7b629c14edd212f825c25e2ca029048792f7726d92669b65b241eb58405d24933158fb9a808ca381e33c338eb1cf248788823e23e29f805784c7bdf27df84f262730ff3d33303534724f0be39108e67631738bb8115c20a4a503d00f3125fe9f1f91a0ce47057915c6c5e257815c9c4af422011c6976b8dc469f510015e1f8efff4f8fce99c8e0af22b80dc8ae4af02b903c95ea208fa05f82f2179d03fb00af0911a9711c03e96a6b3f5c6c6d6e526f0bcb927b7f7bdf0e1e164a1e09ea8c17c2f65e09ca39b0f4a0a6767fb51515d5c88279c531382e99b1985c7b00b8f7d3f5f8f7f3b06afd5cf578f972b469d2bfc1c04a544100fd4efe13c138ff0271f67bcf87fab46719011b91fe3600ae10425241b007a600180850474d5711a800c103001d154c1530d4c27f85f412c003a31f407d45205e8597a170195a0b061f487dc16cef980c268010841d1541900311508d0c05a84275ffc38399dde05edc7c0fefc1c9cae65e047a80863f5e5e3f77c6fc3a1215cc43e39e02a5c783e713e1f2f5343ea245c2712046dad00ae0e3252217007686a3004220b010250a9140234042e3516088e3c90acfe34f474ccb6582f471047d1156228e89d80578526feb78e50e4c65996f0e108c885544287226b0057c2736e6227) (d 111 (wpk 0x3f6e52496a5c7819bbef879e8e27e9cb474f494441444d010ec54f55dc95fd0915c8c872b7c07838a60f83cbebfa7d3e4673019d7e0cf24b8d999e09747037e81be333e05c5e971b8cc4e42fe02bc4a5ae1c6571cd962fe21e97297702e78c1dca1c38c17c9fbc37937ab783b89ffd3862973d665001e240e9fc43c43c6ac7efe6709f2ff2302cfc4838749424224204245404142494893560896380f2173f9cfef7ace735c6389e32d72bce06a1975ae47d0f591a057866afc50ecf33defd6abb843c10e0725c087358aee95f2afb57c8e37aa093f96c6f39a51fe93fae6faacd0674fc27efc5a56e3e9f3f2b323859c3d546a753479a98908e48e8a4802884c605128ad0ec267885406c222afe0e027925ed53bfbaec93d1fe427bdbe027924f2c59b16ec5acde80395bef260c9925390868b9924f2c7924e9e99cdeaefbb1f1f262c995e0d90b01a201e803b2df1cee31bc411178f2f6f70a4c393e269a80d1aa9814b57862a9e3e3d7eff5cfe0cd7e0cccea1e1be21ee1e9de0be0cf007030e1e45ee229ff1cae4fe8bf8170b19c4f53f9c1048643a27eef5afd065b95e2ffaac6b3acfc33000064c0cf298de6f95e41a4e57a780401f9e27826226297b8179b4df1ef29fcfbbe21f0582cf1370589e379c9f0f23c78f25c9bf27c8b0c8321f7cef7e7cfef4fc78b4c9325665d17947808b9a7bf18c42e3fff200105091a8ca20b1c10841f850858a1e7cfa7efc13ccc89f37ea63339b4c26660313ca624fce353acd8c463f796c43d4ff694c6f93f39478471a1e3c601ec10030fa17f16f4f1420ce162772419322fbeaff1c1985c31e2df5c79f5e8c0003f1bbe7cb9f85d7664082bb10e023f9babfc0bc599858b8bffb8bc39d80002b889e98bab993939d90103387081e3d9e7a7ea79e1e9f1cc2bd1e490001ee1f1eca474665f22e080cc354df6c3af7eda3a5cf0419963da67065c824c92f357135d994558218267a40e3215f7a7f3d9e9e3cdb0f3796ceacd63eb5586dc41d30cc0201e57c8bdb93c12f2e8f0393cd6a72b85c7865e0503316d2feefdf59a4dc9c263d1f132f93acd63eb4d88fc23e29d10a2113b92be2feb110f367db2ef8f10ba2911ed86cf8b095fd79fe78fa31e57063d9f7cfc7fd1c2bc5930110112fa4fbea00e5e4ce4e464e9e6c05c4843ee2e7c5023e1cfefbfcfbfabf17d2394768ebccd08085bd389b8bf9e162df15d797a9b11119b83f26a22a4f7f7dfe7dfd5f8be91ca3b475e6684042de9c4dc5fcf0372df2cbcbd4d8888cdc1bef011527df0fcfce99c758e7a0f03c4411f3be5f805784491c933b2291c4fa7df24f013aaa8d3a66c30684f8f2244be5193ca5c2d47e645ea587f6fd3e9fdb8200b1f0fc9f2bdbf4bc052960b4fd3c121804a79f20e0352c21007b85fb65c8efc7bfc2fb757270475cf4ccc7cd1dd1010acad99d991e722223a393991051b8087520fa4f9f8687e1fcefdf80027c9f5cbaf5e8d9c103e1d5885c8bd7e8afbeff82fcde57a4be8310cc342fcc6890242b8ae31a7ee9199e7f1b24491ee1ba92e44944e721c4bff73ff027e15fe2bfe0e21cc3ab2b88e2ffe55fc0a0142bc578c7197f894e158ef51e297e0f9fc7357f4288519702e7e3121f97fdcff8dc15fc57f8310cc3563e2317fe55f8180615c5718c65fc4be1b1dd5314be0f3f8cd5fa188632c0b3f1650b9913eceb7f813c6d36271c9f791e06f173d81008b71d99c5e227a391d26472b9ec8844571889083fcdd5fe05e2d2c5c60fbdc05e1cec00015c6d4c5d5cc9c9cec80819c3740e4f) (wpk 0x8eb67fe57ac7870343230c7df473f01a0a4f057f51fe05a2a572b90c993bf4c5c4922d21a9af2be4df0f503e35450a4d22f0fa4529714a5d0e46f9a51e55e4cf2797cad703ab886c7c064ae290974bfbe26b874cf84b44a27c7d87cba972321f2e160f19e318689c8d4c4ca48109949292a6578609d5c535ee820349706a02d4707987e30f8f63187e943c904791e4d4f80ae13b17241adf738a087d0ff6ac9638266401000176d78045040ad90b987841e8feca1c078d338fde1e03c678002e39feafae79041fe1985cc1ed9ff95eb1e1c0d0c8c31f3c3d1cfc068293c15fd47f8168a95cae4345fefd7125308b484ba5fdf135c3a67c25a2513e3ec3e5d3e9190f970b078cf18c344e46a626524084ca4949532bc304eae29af741a4358fc37ecf0aceb0ac08fb5813e2b3aca723c202288f5895f0df478caf0014af0f9778084126b7dce2821f43fdab258e099c3540005db5f0fa82056c85ab9cf728e078d339ede3c0f110200b93f43c02840ff0cc2811e2f))))) (d 73 (wpk 0x151492170499deaefcc707c9e75c0b19e51e195f13e426e4afa9cd21536fe577e30e9c1ab0a0cd922e0c1971fb1e8a9cc4591d9f43e10c02fe77eb8e7f07de0fbc916f9f63f80af9c9965a6ef8fc31361a72e8640bfabdf53641315582e19b2a0c48534dfd18d01bcc681d168f4d3a0027ce414668704100e0255647fd907b8cf84df049e10780f49e4d21942323f4277c114ba10a70ca10224321f00751c304f04e8fdf0276fcf8ff4e8ae724462747f0932628d7f04462053990eda3d95c0f3f9b981e64f03dbcfa3f420be74926a97780b8a0a726858d9ff9b981664f03dbcfa3f420be749268b91e2bc05c48539342f26e023cfc8f188f386d8e792586410b89782ca8fc05082b8b2159a720c207ce45da39ba68fa92133a2897e49e0445c83be09728009c450d86fdc125909f4ff2c19b06027d4fd1b00b8e2cfda110a9c44cabb30b9e640a7854840cd0c88001e41c8fbc9310e04680c21c2245c408507f049b3852b0e25c2d47e3c400588d09914d208d10450fe1c9e1de392e129bfb249c8f9c302622420847e08a86707ec611622582b38970a99780dc125917d771861a605f0b7f1e1967fa22548d49aaf9ea829e5485cd7c7a41fada38ff2e2579a3c7c07f1f4fa79d064701dc5cfe0c061bc6ebf7477adcfe4c262b8ae4426aeff2e2579a3c7c07f1f4fa39c0e832380ee2e7f06030de375fba3bd6e7f261315c5722234f55723f910098891a030870889305c408507f0ee14ac38970b51fea3f6e4715799081c430c3832660d71f9374048798a143c492f25cbc879aa54acaa876d1e6144f32bf3be107a7fc6e04f8dc073dc0af63a0e6381666389cf70380e37c775f7ccf579cf72388e57ec45156fdd9ce169e20714856339149c1c4e00354b0f68f3908ce08134381a0077a880b124c8a690381a208a1fc5f0ef1c9708d9fab78e0b0c393396f0f062cf910aa8850e44d71e97852cdd36c927407a440262241f91f822a21c1fc184590960b0e25c2a65e0241) (d 72 (wpk 0x5c5412595f5dc61869817c2c0bd1e1967fa22548d49aaf9ea829e5485ea1c7a91fd1f391f78e6f9e3fa687ce3ae7f91f4d9f0bf8fe81002b643118e3fa3e71fc737cf1fd343e71d73fc8fa6cf85fc7f408015b2183774db27e9b8c30d301f85817a3cf3fc7244a91a9355f3d5053ca90bd43991f38604c44841081604543383f6308b112c159c4b8568fec8a85f4fe70d3017598580bd1c423e888a90d49aaf008e829e2a43160e3dfcfd1e64f03ec7e3368fd082f9d249aa5de02e2829c9a169377e9f91634c07acf0d93c82171c912645a4c57c0509053c990c1d3920f47523f5b3fe10aace6c18381a1a7fa3900919850518892f91728fe91995152b954874e7fbe1b6911acd90ac3b6741d6383305c2f04ceb014053bc5342476424491ad5d33ac852159c4972ee47f22013112341800a111260b8810a0fe1dc2958712e16a3f723ef24c43811a0c00508917102141fc126ce14ac38970b51fee7309abe60a755704f17027c2787b1c0ec323f89993c100873127afccf6579993d1088579888ee3f526144f4799bf3bc25e9be2e05f17039dc0dece873382ccce2e7703018de375f7bbdcee46232bec44a70f59fc68e58c74c7e582f478658ff445588a3a2773d2e15b6f7e5f878ed7870f074765e57b5ea39ae0c2cdc28291c63dbf23a325e8f66e545467101bf91e703e727cdf3c7f4c8f83e71d73fcdb3e17f1fd020056c860ddd34d01e9100988907e40b022a21c1fc184590960b0e25c2b47e022b) (d 92 zcK (d 89 (d 84 (d 82 (wpk 0xa83af87d7eb3c36c73d4788823e23d9f2fc02bc2148fc8499c3c6573fab95d53c9fc8fd1fcda5c6f30306c7c45e4ff6c48f0e37d8586a162a64f2209cf5d12bfcaf52a73f0fa7c0a8f730d3f9944e2b1fa14a28b2791da7f2788222e50f5fb8f043c8eff22f16761697178b3b0000232b123d51b2b9ad9d9010218981908874fbfe8efe43c6786970f19e000b88bd072beb9e4103f411042d7cebbfe3bf3c19b06c9ca769d3c23f6c78b95c8fc6bd819cf83e7e18a3fc8b4241e32717e5787e5782ed8171c3a1d78e65c000bc78ff9f32f79732e8102bb10e5eff17e5787e5782ed8171c3a1d78e65c000bc7ab1e3f2f79732e8103386ef5fefc38be4589c2d19d4389c005887ee0907b391fc182685c2f00e3cb2be3bf9071385a33a8389c005885e7285d9c8fe0e1342a16807789f9fbf8bf4607e8c0dac6ced5cc13c7c8c1c50be68ec0af0c5e79c920f6107673caf9f093909034bb809499898b8db89c20da895dce49e202aa486cf1f3395e68438100a5d80286448b1b62610d52576709e002a64300be523f8f7e783360d98b36bc21022ac47f395eb008042fe15bbf1e982fc19bfe6e133984d0e4733a1c84173162cc4df827858dc466745a882180c1993098ae279125dbe8efce11c120428a25c2ac2860b08ea20a24208c492ae2c85ee9cbe3bf9c134164535708d115113ce285d8000521fc2975e2b) (wpk 0xfc543d1d993d1e00bd47b276f14024030e27c8f0a7a21459624c6bca745219497b67924b408328be5f478cd0c305df13c47a0520808319f528f6f0810ae47c5f2fa3c6686182ef89e23d029020410433ea51ede205723dd43b937260ba3d7e270878f38cc6704f82ca705cd725cd722cd0e0f39c00000ef19d0761c4719cae79ce40100570c45490ef8f7e0787e3b82e4b84ecb81ef2d70cd38ccb80033e4bbf9757ccba082be21ec7f716d79fbb8ab0a2a076d5a868e96914c8c91a222021031021215434f54f80a0160f63b8419a5d1fae620b3582d0f719824d687248f4884332090442128aa4c862a673a07d1bcafc0cdff99c1334c1343ce33826698000010e498f643b1623b56a99f613880400fc720c4488cf6cff862af397060e06868fe1e8e84403414a6be65ea3fa400b454ae5721c207cc61d8d4e52ade82096a07e70f2383a9fe389b2c85ca89c30bf476474117cb158dd081929a1080392646e479c43bfea13c20c047083041865fcf8ff208d20e8e32c7883183108e8d742fa6a5fc295220ebb1e20e64cbd79306e85109110ca01ed0213efafc598fc637e7a790fc7a00989a8214a427c70fdb84c2f1feeb54e83a87bf3793886260909e6364ca4c9e4cca3e61e77a4bc34de13381e51333262621ce646545362845f0e981e7510a2128b92c16d705b4d268fd4c74c714ae9a970ae2bda0ec41f97e8f8e7c387364d591f040f8a7c00036350a31624cfc7a7c810360d48830cd1088e01f9371cddbdc4fc4b8b1b027768646a60664e0cec0000fc6dfed5ccec80815cc43b32ee2da721134b90facb0a742a1c5c89887519411da4e1b10423619081567681a44f15f899bff2b82669826879c6704cd30000021c931ec9e998e95aa67d84e201003f1c83111c57efbbd79f4b06f5616872f04e3cc85010d3d395038ba5f972c757254243387711da47ad9973186d26066db81711c9066c1a1f3c399f1cd7a240829482d20c143d1c8050419c3987e48fd7f1338fe38e3da65da3e1254fe60f6694f227c25945144fc654821ea28acfa2043713f1bfe84e58fb164dd3977417a17983ec817b227ca8cb952a44984ebe000044702f41033092121e14003bf11c6381f7a3f14828c7b2f07a3e574205228ae3c85423dcf5c58178b4b4b938c22235b1f2113493be018021908093cc43285e541c3c7f23e39f0ecc59b31f03e07c1222000f1e2c7e47a1c815040d835221bc271fc7c70c38346cc59b4e1c11012055bb95ea80297f0a9df8f121fa3bff3385e7785ed58d67598bf02fc0bf059de02008223c88f259fa633ab687a9677908421c6119f8a507c8fa3efe6e133984d0e27813c09e1e73010084e271788af563753a08f5e62b8b8888463018fc4b82e27f1ec7062686c13909d84f1c48805c1d4d9cfd0d04fa400ae7fe1ec124342e1f8071e0efe47c73e1d98b3663e07ce225078f1624f07c11e87c10124286c1a9190e6079fcf0e7c3b3166cc7c0f9c44a0f1e2c49e0f863d5abe0809214360d47c87501ff8f8e187068d98b369c384204558f672bd6010085fc2b7fe57)) (wpk 0x150f5264125a043ebf166738c6ff2798fc9ab3a12521084f8f1fb74985537dd713cfdb17a00d08803431caa078e402217c449e25c298ae3c45f9337fc9c267309a1c4f227859cc0000178bc563b5189c666f45aacf60710100ce234170e24af7ff93fe4bf17897e6f0bc0f50c4330d4bf119de0300c2b8ae31897eff748d7e33bc86218f70dd5b114a6bdf8337fc89e267309a1c4f227859cc0000178bc563b23a1c562765aacf60710100ce0751889333ce49338397eaff93fe4bf37917e4f50c4330da34481215c5718c4bfa88ee878d92248cb04c473e444798e657f8fb88ff4ffc94f22fd10f2f86e918c671b568f03c378de35889f7fb9ee259fee55b3c4f1ae0ba8f7229c1f5f8f31f93fc97cdcb62709a2c566b63a180c2b1589c4ea313b7cc8ec6231940ab7110e5fe45fa5cfff27fcee05fc2fc1ea188661aa3e2332fc0c030ae2b8c625fcbc1b1dd531bd1e332fd0c43338a2adc3af456ffc9fc9782f85e0d4040c15544197b5151812f885a90568f065f3f434fc3f32e72b2d23d6ccb3038d70c1834687cf0e67c733e99020ac5951e946895760141057621acb724c2a4f8f4f3842b304098428b0450fe1dc584750af1c87590ae57fc7a79c238204c214582287f0ee2c23a8578e43ac85329ca7d4b9609cb2760c7ba72ee5c94fb2c5eca7ca4bc32e54a91564a306369932b2f44093efa2b)) (wpk 0x41523eace2c3c2d2c08f2f02604a23568c22f0e420c665780223b03308d0bc87673c7bf9d88c62781ea86a10b49d04788781e95a0171201bd0f42e9fe7f9cca07ce27c0fa50e9e0a2baa7a847c29887741172a0837d0fa1acf72a5f5dc618698179788516b444791a934af0047416168a90b4c78f7f37303cc4f03e5e842d67491ea93bc02e28237a268553bcfe6e605989e07cbd085ace923d1721e15e0171211bd1342e9ce0b))))))) (d 88 (wpk 0x2a1e908e89ff9f1f9343391e787a39f80d05299108b0885e4d03fc0b44159a570921a160f403e97a1f3f02b817e0be84f197a389d0e0b331eb018c72393f23947b0b22c2b87743e3a2663d8ff3dfe4d0cbc20e3d3c7c3c9c3d7048094ce005845c4d3db14894495c3ba0e630b020f) (d 22 (wpk 0x5a685c49531252047efbf37d50e7c3877f3e4fce8d5ca8182bf3f50215a05757cfb7c6f2c18f060de789e99158642be6d440414408482b00e3debdf6fb1ac6319fe4fb38009e94aeccf702485613d57f5efb7c59ac6319fe4fb3800ae15d99ee03f0909fd2041f7bedf2358c637ebb93c9e7c38005010c57cf6fac85537e63ef7dbcfd6318c7eb1f937dc9e4d3e9c9325395f3dba8942e9be7defb7c8d6318c7a92ea5d2d3c9a7c29904315f3dbaa2168ff081f7bedf234b98c6fd772793cf87000a0218af9edf590ae6fcc3ef7dbcfd2e6318fd63f26fb93c9a7d39264a72be7b751285f37c7defb7c8d2e6318f525d4ba5a7934f85320862be7b75442e1ff4810542f5c83f2fd50e7c3877f3e4fb2ac89f93220609f9e51c085681954f1e3eb43edf23482cc6fd771e2129f1e84862bce17107d590b47f9f5a1f6f91a416637ebb8f1094f81211f15e70b8af28885a3fca8b5607d7ec61f8c67e7a78f05d411880f49e9c435042a28e3df7bebf231f8c6fcf71e2124f279898627ce17107d44a161577df7cbe90cf0c37f3ce6104a69893a13e78a2ba4490aa8fd9150472f4ff3ffbc3fc7813f4c47861ee427d627e41f948139e7cf97d97177230a68807a851094c89401c7fafe61ec303f1dae00793d34092cf4492cbd122e48fae42fa8e10643c64f65fe7f5c3a32e3c5a798142849fc809e931fb0f1171423f66410a1c53764f65fe7f5c3a32e3c5a798142849fca09d931fb0f11712bb320850da9f8f327b2ff3fae1d1971e2d3cc0a1424fe005098931fb0f1171423e2bc86f4dc64f65fe7f5c3a32e3c5a798142849fc00e1b31fb0f11712b15e434a5f7c3d332b223c54ba071c3060c9a5e3cc0800a2c0a156141211412d273fa3860c1934bc79820fad0ab0a0908a061229009c039516ae1c7180b1a6971ec10050be185f143f84491cfe8e1805864d2f1e6083ed16143fc1848a342400f21485575efd7f13078f1e0f079b0e7e0fa7c7c8e2633422153e9e9f20c1252e1c8071e7defafc8c7e319b4f80f71e20fe4c9626189f385c42b250b8ab9f7df2fa433c30d93f00f39841fe84927427cf146f2485947c90d7e79be9389390909590709392325f24fdc541c8084c117e75e74c0415c3ba2f651a6a6f8f7f227127212d20e12724642f927ee23b0e4042607fa9f2a020ae1d207243fdc7c4fe3f06c1f27c047689d023ba7dcc0b0d10fd9f43d81082a2920e403d21ade2f346810264e030a452920c643b143e0820914985601eca34a9747c20016234264534821b21fa23428f89f25c283de02421a53) (wpk 0xb2b808322a195f9fd46278173470e017d22610f42e084b0fe8021e84d07112980d8038f197f3f7189e079a3a7021293a08f64116a3fa402e207f28228635bc65fcfdc62781e68e9c084a4e823d13044a8fe900b8579411431ace5432bf3fa8c4f02e68e1c02fa44c21e202e0861fd0043d07a178b71e32fe7ee313c0f3474e042527411e004c14a3fa402e207d43d0c6b78cbf9fb8c4f03cd1d3810949d047801b0428fe900b856a1e86159ca8bf773389e0bcb902e2ec4d23d2b25395c043171542962f7c3d5b532202543d4b423d3afa1d))))) h (by decide +kernel)
theorem uCl6 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38:ℤ}
 (r0:weu x23 x12)
 (r1:wdV x23 x12)
 (r2:wdf x24 x12)
 (r3:wuj x24 x35 x23)
 (r4:wqZ x24 x12 x35 x23)
 (r5:0<=x26)
 (r6:wiO x26 x35 x12 x10)
 (r7:bZx x26 x35 x12 x10)
 (r8:weu x26 x18)
 (r9:wdV x26 x18)
 (r10:zfW x27 x23)
 (r11:wvy x27 x23 x10 x21)
 (r12:zbD x27 x23 x10 x21)
 (r13:wdH x28 x10)
 (r14:wdH x28 x27)
 (r15:wqK x28 x10 x27)
 (r16:0<=x29+x38+x4)
 (r17:0<=x29+x20+x5)
 (r18:woR x29 x38 x4 x20 x5)
 (r19:zsu x30 x33 x38)
 (r20:0<=x30+x0+4*x5)
 (r21:zbz x30 x33 x38 x0 x5)
 (r22:wqA x20 x31)
 (r23:0<=x25)
 (r24:wiO x25 x35 x12 x21)
 (r25:bZx x25 x35 x12 x21)
 (r26:weu x25 x13)
 (r27:wdV x25 x13)
 (r28:wwy x4 x5 x14)
 (r29:woy x4 x5 x15)
 (r30:zTw x4 x5 x15)
 (r31:we7 x20 x16)
 (r32:we7 x10 x17)
 (r33:web x10 x17)
 (r34:0<=x10)
 (r35:0<=x21)
 (r36:wnY x10 x21 x32 x36)
 (r37:wik x10 x21 x32 x36)
 (r38:weQ x35 x32 x19)
 (r39:wed x35 x32 x19)
 (r40:0<=x23)
 (r41:wdV x23 x35)
 (r42:wgw x12 x22)
 (r43:0<=x36)
 (r44:wgY x36)
 (r45:0<=x0)
 (r46:0<=1+(-1)*x0)
 (r47:0<=x38)
 (r48:who x32 x11 x0)
 (r49:wiS x32 x11 x0)
 (r50:weQ x3 x11 x20)
 (r51:wed x3 x11 x20)
 (r52:wed x24 x10 x4)
 (r53:whN x32 x19 x10 x4 x18 x3)
 (r54:wdH x33 x28)
 (r55:wdf x33 x28)
 (r56:wiF x33 x5)
 (r57:wkO x34 x29)
 (r58:zf2 x34 x30)
 (r59:0<=x19)
 (r60:0<=x20)
 (r61:wdf x0 x31)
 (r62:0<=x5+x22)
 (r63:zHm x19 x23 x10 x3)
 (r64:0<=x37)
 (r65:qbX x7 x22 x10 x4)
 (r66:qvm x7 x22 x10 x4)
 (r67:wki x6 x32 x19 x5 x10 x4)
 (r68:wk9 x6 x32 x19 x5 x10 x4)
 (r69:wj1 x9 x32 x19 x37 x10 x4)
 (r70:zbh x9 x32 x19 x37 x10 x4)
 (r71:wjW x7 x8)
 (r72:wjW x8 x7)
 (r73:wh8 x7 x8)
 (r74:wfS x6 x9 x8)
 (r75:wfS x9 x6 x8)
 (r76:wfS x8 x6 x9)
 (r77:wdf x11 x1)
 (r78:0<=x1+x11)
 (r79:zB4 x19 x4 x13 x1)
 (r80:zfY x4 x5 x14)
 (r81:0<=(-8)*x15+x2)
 (r82:znE x1 x11 x19 x38 x20 x37)
 (r83:zsc x19 x38 x1 x11 x20 x37)
 (r84:zsc x20 x37 x1 x11 x19 x38)
 (r85:wdV x20 x16)
 (r86:xJE x22 x34 x11 x17 x1 x5 x2)
 (r87:bZV x17)
 (r88:bZPN x11 x1 x15)
 (r89:zga x15)
 (r90:bZa x16)
 (r91:(0<=-2+(-1)*x15+x12\/0<=1+x15+(-1)*x12))
 (r92:zsL x14 x15)
 (r93:VDa x10 x21 x32 x36)
 (r94:woo x25 x13)
 (r95:wyk x17 x4)
 (r96:(0<=(-1)*x30+(-1)*x0+(-2)*x5+3*x34+x38+(-1)*x23\/0<=-1+x30+x0+2*x5+(-3)*x34+(-1)*x38+x23))
 (r97:FOF x5 x38 x23)
 (r98:wn7 x14 x15)
 (r99:(0<=-1+(-1)*x12+(-1)*x5+(-1)*x13+(-1)*x11+(-1)*x19+x4\/0<=x12+x5+x13+x11+x19+(-1)*x4))
 (r100:wmN x18)
 (r101:wyk x36 x11)
 (r102:(0<=(-1)*x23+x16+x38+x11+(-1)*x14+3*x15+x22\/0<=-1+x23+(-1)*x16+(-1)*x38+(-1)*x11+x14+(-3)*x15+(-1)*x22))
 (r103:(0<=x16+x12+x5+4*x15+x17+x1+(-1)*x19+(-1)*x38\/0<=-1+(-1)*x16+(-1)*x12+(-1)*x5+(-4)*x15+(-1)*x17+(-1)*x1+x19+x38))
 (r104:bZV x11)
 (r105:(0<=3+(-1)*x11+3*x5+x22+(-2)*x7+(-1)*x10+(-2)*x4+x6+(-1)*x19+(-1)*x1+2*x15+3*x34\/0<=-4+x11+(-3)*x5+(-1)*x22+2*x7+x10+2*x4+(-1)*x6+x19+x1+(-2)*x15+(-3)*x34))
 (r106:(0<=1+(-1)*x4+x5+x14+x12+3*x15\/0<=-2+x4+(-1)*x5+(-1)*x14+(-1)*x12+(-3)*x15))
 (r107:(0<=3+x32+(-2)*x11+3*x5+x22+(-1)*x7+(-1)*x10+(-2)*x4+(-2)*x1+4*x15+2*x34\/0<=-4+(-1)*x32+2*x11+(-3)*x5+(-1)*x22+x7+x10+2*x4+2*x1+(-4)*x15+(-2)*x34))
 (r108:(0<=(-1)*x10+2*x17+(-1)*x32+x15+(-1)*x16\/0<=-1+x10+(-2)*x17+x32+(-1)*x15+x16))
 (r109:(0<=-1+x32+(-1)*x11+3*x5+x7+x10+2*x4+(-2)*x1+4*x15+2*x34\/0<=(-1)*x32+x11+(-3)*x5+(-1)*x7+(-1)*x10+(-2)*x4+2*x1+(-4)*x15+(-2)*x34))
 (r110:(0<=2+x16+(-2)*x10+2*x12+(-2)*x32+2*x11+x0+(-2)*x3+(-1)*x5+(-1)*x7+(-2)*x4+(-1)*x19+x15\/0<=-3+(-1)*x16+2*x10+(-2)*x12+2*x32+(-2)*x11+(-1)*x0+2*x3+x5+x7+2*x4+x19+(-1)*x15))
 (r111:(0<=4+(-1)*x20+x16+(-1)*x10+(-1)*x17+2*x12+(-1)*x0+(-1)*x32+(-1)*x5+x37+(-1)*x7+(-2)*x4+(-2)*x19+(-1)*x1+3*x15\/0<=-5+x20+(-1)*x16+x10+x17+(-2)*x12+x0+x32+x5+(-1)*x37+x7+2*x4+2*x19+x1+(-3)*x15))
 (r112:(0<=(-1)*x25+(-1)*x21+x32+x11+x20+x37+x4+(-1)*x1+(-3)*x14+2*x15+x34\/0<=-1+x25+x21+(-1)*x32+(-1)*x11+(-1)*x20+(-1)*x37+(-1)*x4+x1+3*x14+(-2)*x15+(-1)*x34))
 (r113:(0<=4+(-3)*x23+(-2)*x12+(-1)*x25+(-1)*x21+(-3)*x4+(-4)*x5+2*x14+2*x20+2*x16+(-1)*x10+(-1)*x17+2*x11+(-1)*x3+x22+(-2)*x7+(-1)*x1+x15+2*x37\/0<=-5+3*x23+2*x12+x25+x21+3*x4+4*x5+(-2)*x14+(-2)*x20+(-2)*x16+x10+x17+(-2)*x11+x3+(-1)*x22+2*x7+x1+(-1)*x15+(-2)*x37))
 (r114:(0<=-1+x14+(-1)*x19+x12+(-1)*x0+(-1)*x3\/0<=(-1)*x14+x19+(-1)*x12+x0+x3))
 (r115:(0<=2*x12+(-1)*x22+(-1)*x3+x11+x0+(-1)*x10+(-1)*x32+(-1)*x5+(-1)*x14+(-1)*x15\/0<=-1+(-2)*x12+x22+x3+(-1)*x11+(-1)*x0+x10+x32+x5+x14+x15))
 : False := by
 have r:present (jYk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38) u5C:=⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨r15,r16⟩⟩,⟨⟨r17,r18⟩,⟨r19,r20⟩⟩⟩,⟨⟨⟨r21,r22⟩,⟨r23,r24⟩⟩,⟨⟨r25,r26⟩,⟨r27,r28⟩⟩⟩⟩⟩,⟨⟨⟨⟨r29,⟨r30,r31⟩⟩,⟨⟨r32,r33⟩,⟨r34,r35⟩⟩⟩,⟨⟨r36,⟨r37,r38⟩⟩,⟨⟨r39,r40⟩,⟨r41,r42⟩⟩⟩⟩,⟨⟨⟨r43,⟨r44,r45⟩⟩,⟨⟨r46,r47⟩,⟨r48,r49⟩⟩⟩,⟨⟨⟨r50,r51⟩,⟨r52,r53⟩⟩,⟨⟨r54,r55⟩,⟨r56,r57⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r58,⟨r59,r60⟩⟩,⟨⟨r61,r62⟩,⟨r63,r64⟩⟩⟩,⟨⟨r65,⟨r66,r67⟩⟩,⟨⟨r68,r69⟩,⟨r70,r71⟩⟩⟩⟩,⟨⟨⟨r72,⟨r73,r74⟩⟩,⟨⟨r75,r76⟩,⟨r77,r78⟩⟩⟩,⟨⟨⟨r79,r80⟩,⟨r81,r82⟩⟩,⟨⟨r83,r84⟩,⟨r85,r86⟩⟩⟩⟩⟩,⟨⟨⟨⟨r87,⟨r88,r89⟩⟩,⟨⟨r90,r91⟩,⟨r92,r93⟩⟩⟩,⟨⟨r94,⟨r95,r96⟩⟩,⟨⟨r97,r98⟩,⟨r99,r100⟩⟩⟩⟩,⟨⟨⟨r101,⟨r102,r103⟩⟩,⟨⟨r104,r105⟩,⟨r106,r107⟩⟩⟩,⟨⟨⟨r108,r109⟩,⟨r110,r111⟩⟩,⟨⟨r112,r113⟩,⟨r114,r115⟩⟩⟩⟩⟩⟩⟩
 exact (wyU 74 uCqo (wyU 87 uCqp (wyU 93 uCqq (wyU 57 uCqr (wyU 94 uCqs (wyU 98 uCqt uCqu)))))) (load r)
private def zfo:=tree85 d (rL8 [zFW,zFT,zId,qda,zt7,zPB,zZh,zXZ,zOD,zZH,zXf,zZu,qgs,qtK,zWs,qdg,quG,qsU,zWQ,quh,qw4,qsG,zPC,xb1] zFW).get (rL8 [(uIE),((fun t=>jU (t%268435456) (t >>> 28))),(uA),(uW),(uS4),(uKz),(uMe),(uFA),(uWU),(uAo),(uDX),(uQc),(uCP),(uAd),(uPw),(uEz),(uU7),(uAj),(uBW),(uF7),(uEA),(uPs),(uCD),(uLd),(uCB),(uAt),(uZc),(uHx),(uC8),(uF3),(uJV),(uYX),(uJ0),(uSF),(uNg),(uKw),(uBh),(uZV),(uAe),(uAJ),(uN8),(uMK),(uA3),(uAG),(uNp),(uMA),(uZy),(uDL),(uAS),(uQl),(uQv),(uCX),(uCW),(uDS),(uDs),(uZQ),(uKr),(uI7),(uL7),(uE9),(uIe),(uB4),(uCC),(uNq),(uNE),(uQh),(uKA),(uS2),(uWX),(uKl),(uEj),(uGW),(uA5),(uC0),(uOM),(uIG),(uMb),(uSj),(uBK),(uBx),(uSO),(uEO),(uCH),(s 3 9 32),(uCJ),(uA9),(uMU),(uOa),(uY2),(uHW),(uD1),(uKh),(uSE),(ubB),(uJY),(uGv),(uCw),(uAv),(uJf),(uEh),(uZM),(uCm),(uWW),(uEB),(uDt),(uMc),(uF4),(uCG),(uBX),(uRA),(uD6),(uNH),(uAX),(uSU),(uQu),(uMg),(uOk),(uEL),(uFl),(uDO)] (uIE)).get (uIE) 7 5 7
theorem uCl7 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35:ℤ}
 (r0:weu x19 x8)
 (r1:wdV x19 x8)
 (r2:wdf x20 x8)
 (r3:wuj x20 x32 x19)
 (r4:wqZ x20 x8 x32 x19)
 (r5:0<=x22)
 (r6:wiO x22 x32 x8 x6)
 (r7:bZx x22 x32 x8 x6)
 (r8:weu x22 x14)
 (r9:wdV x22 x14)
 (r10:wzr x23 x19)
 (r11:ze5 x23 x19 x6 x17)
 (r12:wyq x23 x19 x6 x17)
 (r13:wdH x24 x23)
 (r14:wye x24 x6 x23)
 (r15:0<=x25+x16+x5)
 (r16:woR x25 x35 x4 x16 x5)
 (r17:zsu x26 x30 x35)
 (r18:0<=x26+x0+4*x5)
 (r19:zbz x26 x30 x35 x0 x5)
 (r20:wpJ x15 x27)
 (r21:wqA x16 x28)
 (r22:0<=x21)
 (r23:zuX x21 x32 x8 x17)
 (r24:weu x21 x9)
 (r25:wdV x21 x9)
 (r26:wwy x4 x5 x10)
 (r27:zTw x4 x5 x11)
 (r28:we7 x16 x12)
 (r29:we7 x6 x13)
 (r30:web x6 x13)
 (r31:0<=x6)
 (r32:0<=1+x17)
 (r33:wnY x6 x17 x29 x33)
 (r34:wik x6 x17 x29 x33)
 (r35:weQ x32 x29 x15)
 (r36:wed x32 x29 x15)
 (r37:0<=x19)
 (r38:wdV x19 x32)
 (r39:wwq x8 x18)
 (r40:0<=x33)
 (r41:wgY x33)
 (r42:0<=x0)
 (r43:0<=1+(-1)*x0)
 (r44:0<=x35)
 (r45:who x29 x7 x0)
 (r46:wiS x29 x7 x0)
 (r47:weQ x3 x7 x16)
 (r48:wed x3 x7 x16)
 (r49:whw x20 x6 x4)
 (r50:whN x29 x15 x6 x4 x14 x3)
 (r51:wdH x30 x24)
 (r52:wdf x30 x24)
 (r53:wiF x30 x5)
 (r54:wkO x31 x25)
 (r55:zf2 x31 x26)
 (r56:0<=x15)
 (r57:0<=x16)
 (r58:wdH x33 x27)
 (r59:wdf x0 x28)
 (r60:0<=3+x5+x18)
 (r61:zeS x15 x19 x6 x3)
 (r62:0<=x34)
 (r63:wdf x7 x1)
 (r64:0<=x1+x7)
 (r65:0<=1+(-1)*x15+x4+x9+x1)
 (r66:zfY x4 x5 x10)
 (r67:0<=(-8)*x11+x2)
 (r68:znE x1 x7 x15 x35 x16 x34)
 (r69:wdV x16 x12)
 (r70:FOK x18 x31 x7 x13 x1 x5 x2)
 (r71:zga x11)
 (r72:bZV x13)
 (r73:VA9 x8 x11)
 (r74:(0<=(-1)*x8+x21+(-2)*x9+x7+(-1)*x1+x15+(-1)*x10+x11\/0<=-1+x8+(-1)*x21+2*x9+(-1)*x7+x1+(-1)*x15+x10+(-1)*x11))
 (r75:wmN x9)
 (r76:bZa x12)
 (r77:FCl x7 x1 x10 x11)
 (r78:(0<=(-1)*x4+x5+3*x10+x11\/0<=-1+x4+(-1)*x5+(-3)*x10+(-1)*x11))
 (r79:(0<=2+(-1)*x19+(-1)*x32+2*x16+x29+x15+x18+x34+6*x11+x13\/0<=-3+x19+x32+(-2)*x16+(-1)*x29+(-1)*x15+(-1)*x18+(-1)*x34+(-6)*x11+(-1)*x13))
 (r80:jhg x4 x5 x11 x10)
 (r81:jMj x6 x13 x29)
 (r82:(0<=-6+(-1)*x32+(-1)*x15+(-3)*x19+x8+(-1)*x18+(-1)*x7+(-4)*x5+x11\/0<=5+x32+x15+3*x19+(-1)*x8+x18+x7+4*x5+(-1)*x11))
 (r83:(0<=4+x12+(-1)*x32+x18+x35+6*x11+x13+x5\/0<=-5+(-1)*x12+x32+(-1)*x18+(-1)*x35+(-6)*x11+(-1)*x13+(-1)*x5))
 (r84:(0<=4+(-1)*x8+x12+x35+x5+x18+7*x11+x13\/0<=-5+x8+(-1)*x12+(-1)*x35+(-1)*x5+(-1)*x18+(-7)*x11+(-1)*x13))
 (r85:Xbf x8 x5 x10)
 (r86:wn7 x3 x11)
 (r87:(0<=-1+(-1)*x22+(-1)*x6+x14+x21+(-1)*x9+x29+x33\/0<=x22+x6+(-1)*x14+(-1)*x21+x9+(-1)*x29+(-1)*x33))
 (r88:bZMl x19 x8 x7 x13 x3)
 (r89:woo x22 x14)
 (r90:(0<=-3+(-2)*x19+(-2)*x8+(-1)*x4+(-3)*x5+2*x10+(-1)*x13+(-1)*x32+(-1)*x29+(-1)*x15+x7+x0+(-1)*x16+x11\/0<=2+2*x19+2*x8+x4+3*x5+(-2)*x10+x13+x32+x29+x15+(-1)*x7+(-1)*x0+x16+(-1)*x11))
 : False := by
 exact Gap74.uci (jYQ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35)
  (b 45 (b 22 (b 11 (b 5 (b 2 jVl8 (b 3 VdK (b 4 (l (q (jVl~jV3~jVi))) (l (o Vzc (q (jVS~jV5~jVh))))))) (b 8 (b 6 zcZ (b 7 (l (q (a (a (jVO~jV5) (v 8)) (v 6)))) (l (o zrf (q (jVb~jV3~jVA~jVQ)))))) (b 9 Flh (b 10 (l (q (jVb~wiA))) (l (q (qXI~qew))))))) (b 16 (b 13 (b 12 (l (q jVx6)) (l jVx7)) (b 14 Xmh (b 15 (l jVx8) (l (q jVl9))))) (b 19 (b 17 (l (o (q (jV9~whJ~jVY)) jVmA)) (b 18 (l (q (a (jVV~jVy) (m 4 wgN)))) (l jVxl))) (b 20 (l (o (q (jVs~jVa~xqF)) (q jVmB))) (b 21 (l (o zC3 xIq)) (l (o qys zpl))))))) (b 33 (b 27 (b 24 (b 23 zfR (l (o zpZ (q (qqD~jV3~jVA~jVg))))) (b 25 (l jVmC) (b 26 (l (q Foa)) (l (q (zrb~zBi)))))) (b 30 (b 28 (l (q (FrL~qKu))) (b 29 (l (q (jVc~wgT))) Xnd)) (b 31 Fn8 (b 32 zMS xPN)))) (b 39 (b 36 (b 34 (l (q (VFn~zdo~jV4))) (b 35 (l (q (Fq7~wuL~jV0))) (l (q (jjf~wiq))))) (b 37 (l (q (jBh~whX))) (b 38 wss (l (q (jVi~zuN)))))) (b 42 (b 40 (l jVmG) (b 41 zgQ jhW)) (b 43 wmc (b 44 ws5 zBo)))))) (b 68 (b 56 (b 50 (b 47 (b 46 (l jVx4) (l jVx5)) (b 48 VYh (b 49 xTx (l (q jVmH))))) (b 53 (b 51 (l (q (a (a (a (a (jVw~jVo) (v 6)) (v 4)) jVK) (v 3)))) (b 52 (l (q (jVa~jVp))) (l (q VNE)))) (b 54 (l (q (qon~zh7))) (b 55 (l (o zpw (q (jV1~jVv)))) (l (o zpw (q (qSZ~jVV)))))))) (b 62 (b 59 (b 57 zgf (b 58 zec (l (q (jV0~jVm))))) (b 60 (l jVjO) (b 61 (l (q (jl4~jVZ))) (l Xiv)))) (b 65 (b 63 zMw (b 64 VkB VnQ)) (b 66 (l (q jVx9)) (b 67 (l (q (zq2~zye))) (l (q (a qXG (v 2))))))))) (b 79 (b 73 (b 70 (b 69 (l (o (q (xUg~zHS)) (q (Vt7~zsQ)))) (l (q (jVr~wgF)))) (b 71 (l (q (wrF~wjS~jVt~jVF~wir~jVe~wkw~jVH))) (b 72 (l Fdo) zh8))) (b 76 (b 74 (l (o (q (qJj~jVJ)) (q (zLE~jVG)))) (b 75 (l (o (q (a (a (a (a (a (jVA~jVW~wgb) (v 7)) jVe) jVM) jVD) jVG)) (q (a (a (a (a (zms~jVx~jV6~jVF) (v 1)) jVo) jVB) jVJ)))) (l jYw))) (b 77 zh9 (b 78 (l (o (q (a (a (a (v 7) jVe) jVD) jVG)) (q (a (a (a xsd (v 1)) jVB) jVJ)))) (l (o (q (zq2~qtk~jVG)) (q (xsJ~xNA~jVJ)))))))) (b 85 (b 82 (b 80 (l (o (q (xXd~jV5~wiR~jVd~jVM~jVZ~wf0~qfk~jVL)) (q (jlh~jV3~wjk~jVw~jVo~jVn~whp~xVd~jVk)))) (b 81 (l (o (q (FdC~wf1~xNA)) (q (jTC~wgh~qtk)))) (l (o (q (Fcv~jVk~jVw)) (q (qd9~jVL~jVd)))))) (b 83 (l (o (q (a (a (a (a (a (wtS~jV5~jVo~xtr) (v 8)) jVn) jVF) zCy) jVG)) (q (a (a (a (a (a (a (a (a (k 5) jV3) jVM) qV8) jVA) jVZ) (v 7)) zh7) jVJ)))) (b 84 (l (o (q (a (a (a (a (a (a (a (k 4) jVI) jV5) jVZ) wgN) qfk) jVL) (v 5))) (q (wpB~jVN~jV3~jVn~whJ~xVd~jVk~jVE)))) (l (o (q (a (a (a (a (a (a (a (k 4) jVA) jVI) wgN) (v 5)) jVZ) (m 7 jVG)) jVL)) (q (a (a (a (a (a (a (a wpB (v 8)) jVN) whJ) jVE) jVn) Xf1) jVk))))))) (b 88 (b 86 (l (o (q (zj1~jVE~wfP)) (q (a (a (v 8) (v 5)) wgg)))) (b 87 (l (o (q (jVP~wgh)) (q (xpw~wf1)))) (l (o (q (zzp~jVQ~jVK~jVW~jVC~jVd~jV0)) (q (a (a (a (a (a (a jVO (v 6)) jVq) jVx) (v 9)) jVw) jV4)))))) (b 89 (l (o (q (zMX~jVA~jVF~jVk~jVP)) (q (a (a (a VQl (v 7)) jVL) (v 3))))) (b 90 (l jVyA) (l (o (q (a (a (a (a (wh7~wj6~wgA~jVY~zI9~wgg~jVk~jV5~jVw~jVo) (v 7)) (v 0)) jVr) jVG)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (k 2) wj7) wf8) (v 4)) qc8) wfP) jVL) jV3) jVd) jVM) jVF) jVj) jVc) jVJ)))))))))))
  (d 54 (zfo 0x47044e011f744894a4538004646bd7d161051228d0840f9c03f78a2a64a47125a35ebf11220a145180f81f001108846451b0807c0900e09) (d 72 (uA 0xa8405e) (d 21 (d 76 (uA 0x866f55) (d 73 (d 55 (zfo 0x47044e019c9af6b591e2f939e23fa83b5f49051128e08c0fa1602222282529482256240581f0a07) (d 4 (zfo 0x384d1d5b4cd63f3e17176a291e9a53a2ef8ec5a6110fe40303c3b39551f2f006737335f232560d8ef1035f60791cce3363d7c402fa4de7f46946421fc63c271be10894a63da12de6faf9014268341b03e208238bcab489424f3e9392921c984292c2eb57c4c2419c6b5d5f3cbc3c9fcfbc9dd3cd03c9cfc99c9cbce8695d0115dc98642fcb0c101de2a6bfbb328ecaaafb0904950b024b980f3bec07a47b3d833ebeca4523e59982280882b8897fd32113315730000524a370a1e4f943c06688f5cc8080ff4292007027902bedf879acd62b36797ac140a51aacabcac7a3eacbc66b08faeb25128fa7cac788023f97fd323132f5730000534b3b0b1e4f965e688f5cc8080ffc2d1c06a1f900c3babee3c39ba5f88ac5c52c21792dc789e3c0cfe204f1122f9b9ca806e1b8afb7e1e6b358adb3d7ac94a3559839b1e8fab5e335847fca051ac944a7d3e56784188cc89007c7174e012795d72e3d5fa7263c199f4cd8f22a0e960dbaff40a42f13a96a1c9a3ae485865a6cb375c54580a114241201e4c53f52ca59cb7242400814f2964e052892f894e5913fe492383614a04167991f0147032c2381e5fd6ad0897c912b526c49425f343ed17fc9390c500af679181884e27) (zfo 0x140384d45385c405030390a8a3c8d53371f002e41e3c501f25a051f232560a124361801f4950550c9492b2f848e42ca9968013f8820f21f10f5e1a077de9dfc3c8f21ca39c201888a7ca3a108c0501e26388a8d33674280a229f2bee978224a0e61530dd448a0a60f18c6a049280e522cad410c6af8808234341901e84eb2a53c9aa62672f1f2287a682b32b4121d78fa184e7fc261801cca341ec7e181861f80d4383a7bd4191830be6fc3eb2cf3f0609728c7e1655712116657098ef2096a488e102fcfa31a965b140b16a89617b13225a58fc211b185163e7b2f22e10e4e742744c3cc3e380fcf978fa0def80002b8f8399818bafb83b78808338646fb95fe7ca6532581c96845b91c847b059fbce3f88ef72588414d0986a0795209c88a832302efc793dcf1c99f7f945fa2ab2c9b24d257c6823ca34a561792ef52d79efcff6750d72a91cbd53307abb968f36a397b8a04b38e1f555edd14b969aacea211ae5df9efce89bcf1c99f083ebf26c335528da38a27d5eb0cdf5ed121999e258fce673f39c64cf0f32f90be894d39f5e30072115a42b31e88a2a0cd21852c383468562b5e0c086408c7b77a88405f8c24484849892a5d369480da891a59246da0901254d49ac1c1594d4491b5f9236d24849338400d0c89c079bd7e979cb2c336bd76349a577ef0fcf9e575fbed7b3a5d398625b8c0c5f6fa3e3f6b1fa3c422fac78f6c5a9d7e622d9585247d253544015c4e2532ca10a9406baf840834578f1b678e386dae000b8e1b67fafe208af88208d0a05207d820d0d0b9b8c8c84e4bb8b8399838bbcdcf2884c53b7de4bc7164cd92fac348d35fa7ee78ae5fbf67fcd8e93a738624f955f49dd45120522f09d45120e087820c30c79e2fa910a8978efdb26ab358fd1e4c5d9c6523c87a538f5f3ebc5d10a48f2e710894683d8fc3030c3f01a870648741e86c5c3c91ebcf43c49035744ddf00610a110980f264febf4e4e6ec4e044000a49c94607ce420dcddf0a7870c02ac99f807201990f40f2ff5fab2b270362f0444564636062e25eec1cece3f127860b822d9978072019a1000f224f))) (zfo 0xdc114441391c0470607d82cdcd6b0f3cbe002784397e4215a42053d6a913ccc2210c71213c660ae797c4106d0fa08e183f8efc3264cff8b4a8d380042d09af9ed7e9710a147430ec659667dd14d43f5bf5f4810511a0f0880f22568238985f8dfc698f67c17a9a449e45624963d1db0eea154294fc7061fc6fcd6909f10b49c2423d1f0538f5ed84c21fd1342a4ddfc77e32cb47082d341e45ecd7e1010ff2264244bcfe37e6b484f885a4e1211e93821c7af6c2627d1342949c807063c7e1f9ad61e3cbe0027a5397e4290ac1f47d6a94a463a8a7008413cb89107e02e279111aeb948308bfde28a89691c4968d7afc448828514603e07950a2d))) (d 80 zt7 (d 77 (zfo 0x4011f8408c1a8408906210c86f2f8820dadefb7503b0fd55274f22b76f5f42a0dace107db5233075b2d49c3c09007218042b757cb2122befdbd607d1cfc9e4c5d9d247a564a74793d78b8aa142ae07) (d 81 zPB (d 4 (d 68 (zfo 0xe4737133d82d4806232fc17702f079e5e645e172117c87bf8f8c8f262ec63f8ca43169c5e5f965c5a31e5e39b560811773e7dddb93b2448fb872642f67d2d24737133d72d480a05193976518143c540734a8fb9234d92bb7274440a147243067c482cd68531db1a17069a0154d22caa2719a138253c4954d2fac89643765dba5a389a61708fe2cfe70b258ad0570c223c097a4f429902660512ab5f182277e910424a68604403c70e0bf8ce9e1931681f1486e010209aa2c918c4f042951f288409e134043b63c985c3f80f300f416c7e4615883d002b57a5dc1c268482a03d897134738b137ac8bcfd396acd8fcc1e45c477a322863eca8f77b62ce127623a8874c39b4ef718e1b2e0960e1a964fce82da6754c2649226cf085abf8c316e13bcb6593a6b696cdaf7142d6e0594da1b57a66fb72e4051f925d03b92324a8566c420f9b4e36840852090d8ba07898e1860c695ab092c1e32170a85ad13193822aa5cd0e16810b5770a29) (zfo 0x12d1cdc4cf4720b96adcf438403187e6b5878fb58009e94df2148560dbef61595587c2e95ef2e7ee1f3927c7cbe000e5e3d95f3e180c320c314281981ef0b3be7371f279f5f05797263f8b27f1e1e5f0f2b4eb2ff46b27f3e3e3e2b8b26fa21bdf464a59a403831a2fcb56ad382fad58204bc479a10051bd92247cc19121633e2f2fcb568c39f05e39b560811774eeedc9d92247dc39321733f17e9184fe2310c2341c08f04788d23444a31ad5106823544c748d2b01d5d1220424c68604603c2970e544737133d82d4999f7a096311450e484d1a08cbd7c901868a342603c82706107e5d85059cb24c78472c00156f55453105115c2779ca1eaaab3c0bd986f97fa6e7c7c3d0fc1813834f000032f26d6cebf0d3c40419c3877ec0e9d77ab26ea6eaa00cece9e44cc1b75e4d60bc1ce78e24f5df7df2f87c1e3ff3f81c9be120928c5e477eda31c9be52291f8d12e888e7de39f25c3664c179c38719d3040938763f4628515d8856e3bc7eb7333d3d65ef83cc1b358005f4ebe36de5389dc1b3f211a0b6f192e876df8f1fadccbf4f59b1e6758005f2e4cf3f1332f93e1f70fcfc860a71e86edba518a46568465495a22d76e52bf2148284d0984a07cbd2458be114c0c98440d1c4b0cadc24640e24524707cc023a5c82e2464bc0aeba454008480d0b89c07904760ce9ac3864cfd8b26949b7115c4d3e346bf4854850d7c58e308eb58e32cff4d05ac741e4ae4dbcd35f168a909cef7cfe833c47f021d087411d90f1f410e02012e97c443e72b9d3e821c853fa4e10a29a161180f1245)) (d 88 (d 61 (uW 0x4f4a8141894047214e5321) zWQ) (d 87 (d 83 (zfo 0x2ead4747414e414603a7f94966e8e26a6d9d3219e21c699f4b805ea64e9e0824a34f89442b490aa90c6771c18bdc79a323c8e6b7f5810b59d0947884f1b6f2722610f94342d061119e0e40f66e3a78c8f239acfeb0216b3ac8f15edd3c84c20f52342d0be6f4db8f4e8e47c8f3ae7fa170a2bae7a1347c43128dbe27924c978a0e85d0ea6718ad438347414a414142450525f1c209ca488ac924b33a288632c313e78bb0000fafec820ac906192920a80f981c3b3fb7f65e47c8f81f87e4dc741f000170e3d38b069e7e57c3163d07c8106c9874112577ab4b20ea37e7d7093f50ada49658a5e8001a4dc515532f47af9e9040f219f0da4f343913c21561dc26ad280109301c0402c074892e4132c0f12051aac9a2e0711da047a55b112647b257062214490a22408d1262e7d0aa420f47f5480c9878440804040c246504a909992601046f641c66b99dd2184c20b29a386a8000e397f4fa2089ae214c5f68d8266ea25da1e49c42108c2708a1c92909a6298cac87000baa99b684a428e9aec22144fde1fdf47e55e983166c78703f8c3546a97f2feabf6b9bfafedbe1fc63aa7563fd9f22243f6689c9601008e21c8a821048174121d524851c2a84e2180622a9d608e45492390887f0b9d57c9c8e9708f0f2791cd9c5d1e0ba1759c6edb047374f3a5d1e2ba5773879079d38f7278fe1f28f978e6eb1f000bce8b19fc76f98f8c060fe4838c50b07407bd39e7f453cabe0a7853b784c794f272629c00008f53914f1e932ba70c1e3e72629d00803c74383c98a303932bf21f0fe03d07a0b121f9185697fad2a228384d0985407abf21f0fe03d07a0b121f1395621eaff38d2a228384d0a85c07ce55a38e891da9fa897a9391c0ab6d3b320a15089ff12227ba783d665921dc210802061361a0f01e37) (zfo 0x591756a3a3a0a720a301d3fd5104714114db3cc9d10e34cf95cb2741249d3c00cb469e228926d7d58869878c0b4b3f578bd51e967a8fc7e32b8c5f394043838e443d4f56103611c8e1b2715c71e1d1380157a9fc44da29f1c010dcfc081020188717fa9a1f37c6f87d1f14937a76089d3d32b451286cb148557bcc93287abd43e5f37fce705c6719c9ef08c5b10c9e7080201f1cc32bd1330c7af263c7c3e09224c3279ca028198b5779da79f5972061f270e4968fcc4ea4ef2713a184b739da79f597202236724b47e564ea4ef2713a18496fba882f8b431318003f23427a01112f0f1030c10805007bc7c51e47af43f3e5e7fe9e8a5e3e5e27e08296525c38b8fa7afa9688716b8e0c40d6a1c1a3a0a520a502567c708611d0f87f8769e5a0700497c5083963c407104c742c647dd6fcfbb9eaf49692c25a6975465c992cf18c879b9bac98a09f51b4f18586e4c9718d65348a15f8c48bf8f3e3f0c13820c0f824c7ab08104d936993029d5b1663061d0ea9c8795bf2c8bad59395e70431c50d724e327c000b0c32c8dcc9b66cb2626100826d35c838c91108c07b7541015aa89c74fef939ae28d0a149d93b5d47f9f420dd10a6539791ebe11236a8fcf88157922ac3abb12704481024ccc812624dd0923c2751a93020449f8d56e9c87353931050502e03018a8e8090205008480c004880140a582c112210ca43401048224408a458c5508914f8abb6cbf18c33568795b96cdb16c1f1eb7a878a078a0bc12048cf33cb3276c9a73e5d2d2b4a82292f24892276c0b272c849c9110ce079b7799963787ea0ffadef33cc734dcfb31e714339ce72fcb7f732b7ccdf2e53f1c97273186131f0cc34f98169c3e849c8d08c607ff063e483bf2e72651cb9e0871e3604381fcfa0de94f3e3c43b0103f211df9faf93fb3f9f9b81813f970fe85149100ba0787100eae47efcfc4f8b030b0b63f0e9600002e2e2e27effd3cbe3a5880823a988794ba5eaa5765dc31c71a51693c388e087a19ed242fbba488c47c86e38ae1841050c88007904c5d1cf8f23ecfcbe18170c1b1fac0001e3ccfbfebcfa7b10213ab10ce8f15784e00001850420825c1148e4815c410868714d2fcbe4ebc414c7e878349d144649e923105192910ac0fb237)) (zfo 0xb26ea48e26c19d35870c99fa30b49b7041189a7c421de971099af1c18308eb44238cb7cc20b2c741e10d010dbcc44047c87906101990c80f623d93c47359fc7885ace4c78855b74f213087f43d0a927308eb44238cb3fcc20b2c741e1017836f31104fc8790af4728261c18f047c678b7cad56ab1e43b1a2938e92418f1cc6ce3051b8cc65d72ba09312150fc0fac9c88209245ac330e50a2c5834e3d5800075fec4082b91097bf981d9c1fdbfbf1f1f0f43f26e1d3c00009c1c5d8c0d3cfcafc74f10103f740ee970ef04b5dfe7dae2bd00b5605a44a45e3e03de000d741413938bc07afd710178f8237a020111fb7162302fd3fbd7c7f89835ccce644f2339800002f13fa592cc62759997c84422339880408f7082819e1440f24eb892b91840e9e2d1244e26a89182007845713220bad410c3af200e582cdfe7ca71ff2f378bcd97e3a0b1f781c0e4b0085cba4bf5ce3aa7bc8a450e82c7de472393649a01431157a7a698ba60cf90fb178fe28098a1588cb3a0000b1e64f0975e62e489167440846e0e3033a2081e48499f8b4f90d708e51c23e3704e24d1ec89394fa624eec8f9a0a01389347c828a022273e4eeb90b9898cc26115258924d0c5213bd58c94c8f249af9880219f2e984a5558950830838ccb32350e3316526d8a7019128f09c384c77948bb2126342a2101e3d3ddbe6b0fd6261424e2d3c134a660f71f60fc3162c63d0080122c5041c0c2041a1001f1040383033751d0fe75d30d0b8821fca1ec78ba6cba5e820823ca295921970e1cc64b67ff98bf84f49e13e69fa849e4f466c82077b833e69f917c3cbea1414240cc19a4f4668ce7290883aa10423462e81e2c17c19b3fc7bf0ae94c2b9e10a7a0063caef0bc9fe5873a6af064e5e63cbe8484400c707095de1e137973fa10524442f81f1970e0823b424791d47448345cc1d271c901e8c8c30c9931e0db9d2401031c904e2c8b423eff15441a34d2c0c6c582c0589889008a588d022288f49f1908e22229d01aaed17c220eee3830e2518ac879e7c79fb088d197b25f4c5e09b48bec203266508231ba1b30e401cb059bfcf94e3fe5e6f179ff4163ef2f92c02172e96fd32fc38ea9ef229147a0b0f87cde5f2f93649a01466a2bede8102dfbf21fcb362dff027d972654b96f9978c75753ec8101e04387365cba66b96a0e423422501e78bf2cd8b3e4678072c8d59774cbc7365cd191ac14b962c7cd17a1aecec4389bc9ba72f33cb563ed1841e48dcbf8b45f7b97081bc24ee7cb8f2f435d7c70614f1e218cb20234c2151cc016b217d026040444531e42bd5c9c69e3e21c72e7ce9922b479898170047efc181411c14224a0899864a43ad3c53c788632c808d30854741697740581060400401a42ad1c8298531744e9ac386145b13822499b162445dd317a26c7ca140409db6031c1c6066c4003ea8c96441f9251e1704925c82324a8c48ce224fd080c34f2442fcfe22d06c133751729058288450085212252134c5319590e00175533b109043b851d35d844289eb0dcf12439d0905ce88450085213f84f71dcb1214cc1c5773a150ee147dd59a440cdf85e245104859c1606d16c10760125341db0cd71c5c410468683203e9d04c498e5d84c64e88b0f460c72a329807df5f45042bcbe38a2af47b5ab881115f51125098a089450d2a0e121f04482086a483403c709860518b1f81e0f450f03c405edeac44c64ac21c9d0940400844221c00e611783d50c8060a38e21478bf02bc7c60e1c8cc27bcfafa807243991e74e2f22774c60a463dcaf25c0c3dc5ccc390fcf4ee3c1a3463fc2b3c171773dd37165ddab7868fe3ccc2dc5e6ce55946291947f3acac3800aaedca1e439078f7b25d))))))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,⟨r6,r7⟩⟩,⟨r8,⟨r9,r10⟩⟩⟩⟩,⟨⟨⟨r11,r12⟩,⟨r13,⟨r14,r15⟩⟩⟩,⟨⟨r16,⟨r17,r18⟩⟩,⟨r19,⟨r20,r21⟩⟩⟩⟩⟩,⟨⟨⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩,⟨⟨r27,⟨r28,r29⟩⟩,⟨r30,⟨r31,r32⟩⟩⟩⟩,⟨⟨⟨r33,⟨r34,r35⟩⟩,⟨r36,⟨r37,r38⟩⟩⟩,⟨⟨r39,⟨r40,r41⟩⟩,⟨r42,⟨r43,r44⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r45,r46⟩,⟨r47,⟨r48,r49⟩⟩⟩,⟨⟨r50,⟨r51,r52⟩⟩,⟨r53,⟨r54,r55⟩⟩⟩⟩,⟨⟨⟨r56,⟨r57,r58⟩⟩,⟨r59,⟨r60,r61⟩⟩⟩,⟨⟨r62,⟨r63,r64⟩⟩,⟨r65,⟨r66,r67⟩⟩⟩⟩⟩,⟨⟨⟨⟨r68,r69⟩,⟨r70,⟨r71,r72⟩⟩⟩,⟨⟨r73,⟨r74,r75⟩⟩,⟨r76,⟨r77,r78⟩⟩⟩⟩,⟨⟨⟨r79,⟨r80,r81⟩⟩,⟨r82,⟨r83,r84⟩⟩⟩,⟨⟨r85,⟨r86,r87⟩⟩,⟨r88,⟨r89,r90⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def wyO:=tree85 d (rL8 [qsQ,qSj,qRz,qxX,xoL,xes,xjE,xeE,qRt,qGc,qNj,qhV,xjr,xkV] qsQ).get (rL8 [(uA),(uP0),(uPm),(uIE),(uAd),(uBQ),((fun t=>jU (t%268435456) (t >>> 28))),(uJU),(uIq),(uAw),(uBA),(uFg),(uAj),(uOC),(uBh),(uP7),(uCG),(uC8),(uQW),(uAt),(uAe),(uE2),(uC6),(uFl),(uV0),(uaE),(uTK),(uQV),(uC9),(uMe),(uWJ),(uCB),(uBx),(uG7),(uL8),(uEg),(uBO),(uBi),(uJ),(uSh),(uDK),(uGE),(uHU),(uF7),(uCP),(uHM),(uB0),(uNl),(uAV),(uSi),(uJi),(uGp),(uZU),(uZM)] (uA)).get (uA) 7 4 6
theorem uCl8 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32:ℤ}
 (r0:wdV x18 x8)
 (r1:wuj x19 x29 x18)
 (r2:wqZ x19 x8 x29 x18)
 (r3:0<=x20)
 (r4:wiO x20 x29 x8 x6)
 (r5:bZx x20 x29 x8 x6)
 (r6:weu x20 x13)
 (r7:wdV x20 x13)
 (r8:wzr x21 x18)
 (r9:ze5 x21 x18 x6 x16)
 (r10:wyq x21 x18 x6 x16)
 (r11:zkP x22 x6)
 (r12:wdH x22 x21)
 (r13:wye x22 x6 x21)
 (r14:0<=x23+x15+x5)
 (r15:woR x23 x32 x4 x15 x5)
 (r16:zsu x24 x27 x32)
 (r17:0<=x24+x0+4*x5)
 (r18:zbz x24 x27 x32 x0 x5)
 (r19:wqA x15 x25)
 (r20:wwy x4 x5 x9)
 (r21:zTw x4 x5 x10)
 (r22:we7 x15 x11)
 (r23:we7 x6 x12)
 (r24:web x6 x12)
 (r25:0<=x6)
 (r26:0<=1+x16)
 (r27:wik x6 x16 x26 x30)
 (r28:weQ x29 x26 x14)
 (r29:wed x29 x26 x14)
 (r30:0<=x18)
 (r31:wdV x18 x29)
 (r32:wwq x8 x17)
 (r33:wgY x30)
 (r34:0<=x0)
 (r35:0<=1+(-1)*x0)
 (r36:0<=x32)
 (r37:wiS x26 x7 x0)
 (r38:weQ x3 x7 x15)
 (r39:wed x3 x7 x15)
 (r40:whw x19 x6 x4)
 (r41:whN x26 x14 x6 x4 x13 x3)
 (r42:wdH x27 x22)
 (r43:wdf x27 x22)
 (r44:wiF x27 x5)
 (r45:wkO x28 x23)
 (r46:zf2 x28 x24)
 (r47:0<=x14)
 (r48:0<=x15)
 (r49:wdf x0 x25)
 (r50:0<=3+x5+x17)
 (r51:zeS x14 x18 x6 x3)
 (r52:0<=x31)
 (r53:wdf x7 x1)
 (r54:0<=x1+x7)
 (r55:zfY x4 x5 x9)
 (r56:0<=(-8)*x10+x2)
 (r57:znE x1 x7 x14 x32 x15 x31)
 (r58:wdV x15 x11)
 (r59:FOK x17 x28 x7 x12 x1 x5 x2)
 (r60:bZV x12)
 (r61:bZa x11)
 (r62:jMj x6 x12 x26)
 (r63:(0<=-1+x4+(-1)*x5+(-1)*x10+(-4)*x9\/0<=(-1)*x4+x5+x10+4*x9))
 (r64:jhg x4 x5 x10 x9)
 (r65:wmN x13)
 (r66:(0<=3+x11+(-1)*x29+x5+x7+4*x10+x17+x12\/0<=-4+(-1)*x11+x29+(-1)*x5+(-1)*x7+(-4)*x10+(-1)*x17+(-1)*x12))
 (r67:(0<=3+x18+(-1)*x22+x11+(-1)*x29+(-2)*x5+4*x10+x17+x7+x12+x14+x32\/0<=-4+(-1)*x18+x22+(-1)*x11+x29+2*x5+(-4)*x10+(-1)*x17+(-1)*x7+(-1)*x12+(-1)*x14+(-1)*x32))
 (r68:(0<=3+x11+(-1)*x29+4*x10+x17+x7+x12+x5+x14+x32\/0<=-4+(-1)*x11+x29+(-4)*x10+(-1)*x17+(-1)*x7+(-1)*x12+(-1)*x5+(-1)*x14+(-1)*x32))
 (r69:(0<=5+(-2)*x18+(-1)*x8+2*x11+8*x10+2*x17+2*x7+2*x12+2*x14+2*x32+(-1)*x29\/0<=-6+2*x18+x8+(-2)*x11+(-8)*x10+(-2)*x17+(-2)*x7+(-2)*x12+(-2)*x14+(-2)*x32+x29))
 (r70:bZL7 x18 x8 x0 x7 x12 x3)
 (r71:(0<=x8+x0+x7+4*x10+x12+(-1)*x18\/0<=-1+(-1)*x8+(-1)*x0+(-1)*x7+(-4)*x10+(-1)*x12+x18))
 (r72:(0<=(-1)*x6+(-1)*x4+x5+2*x9+x15+3*x10\/0<=-1+x6+x4+(-1)*x5+(-2)*x9+(-1)*x15+(-3)*x10))
 : False := by
 exact Gap74.uci (jYi x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32)
  (efAL FuC VqL (l jVll) ww3 (l (q (a (a (jVS~jVw) (v 8)) (v 6)))) (l jVlm) jY6 (l (q (jVl~whA))) (l jVln) VGk (l Xlk) VNF xLu (l VLW) Vw1 (l jVlo) (l jVw4) (l jVlJ) (l jVw5) (l FBj) (l (q (zrb~wzs))) (l (q (FrL~Fdf))) (l (q (jVM~wf1))) (l (q (a (v 6) wgT))) VFu zMS XjZ (l (q jVlp)) Fat jR4 wtP VeR Xjm xpy wmc ws5 zrI jZn (l jVlP) jOT VJB (l jVlq) (l jVls) jPk FLh (l jP4) (l VFg) zdm zgf xGf (l (q (jl4~jVT))) (l jRk) zjZ VkB VnQ (l (q (zq2~wwG))) (l (q (a Fco (v 2)))) (l jVlr) (l (q (jVo~wgh))) (l (q (jVw6~jVH))) zre zHD (l (o (q (Fcv~jVN~jVs)) (q (qd9~jVI~jVV)))) (l (o (q (xsJ~jVD~wzs)) (q (zq2~jVB~wwG)))) (l (o (q (FdC~wfP~zNE)) (q (jTC~wgg~qpI)))) xiV (l (o (q (a (a (a (a (a (a (a (k 3) jVG) jVw) (v 5)) (v 7)) zye) jVT) jVI)) (q (wmT~jVJ~jVd~jVE~jVF~zBi~jVg~jVN)))) (l (o (q (a (a (a (a (VVi~jVb~jVG~jVw~wkw~zye~jVT) (v 7)) jVI) jVK) jV3)) (q (XmK~jVO~jVJ~jVd~wlU~zBi~jVg~jVF~jVN~jVq~jV5)))) (l (o (q (a (a (a (a (a (a (a (a (a (k 3) jVG) jVw) zye) jVT) (v 7)) jVI) (v 5)) jVK) jV3)) (q (wmT~jVJ~jVd~zBi~jVg~jVF~jVN~jVE~jVq~jV5)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (k 5) wjS) jVA) wgh) Fdf) wkN) wi5) wgF) wiA) zuN) jVw)) (q (a (a (a (a (a (a (a (a (a (wtS~wkZ) (v 8)) wf1) Fco) wjq) wiD) wgT) wiI) zQ5) jVd)))) (l (o (q (jbY~jVA~jVj~jVF~jVN~jVP)) (q (a (a (a (a (a jVn (v 8)) (v 0)) (v 7)) jVI) (v 3))))) (l (o (q (a (a (a (a (a (v 8) (v 0)) (v 7)) zye) jVI) jVn)) (q (zj1~jVj~jVF~zBi~jVN~jVZ)))) (l (o (q (a (a (a (a (jVQ~jVY) (v 5)) jV6) jVM) qtk)) (q (a (a (a (a (a zPA (v 4)) jVE) wgb) jVo) xNA)))))
  (d 45 (wyO 0xf0f900fd02200884223220e2280907c1078f040820372130fc899c60170bbe1f7280e247a47e3926d5f1240340f141a240580180e0b) (d 60 (uA 0xa24058) (d 10 (d 62 qsQ (d 64 qSj (d 63 (wyO 0x1170905f9fefcbc37a856c2b0ba93903e8419097acbc85a1730f8206265c361b8d0fc3f79603c6e1059e63c20aea2043e23c03080c9852371fcfefcbc1f76b094979f9403e40899017aca49401bc63e07189980d86e48f0be3f9fac1b8849eb261725200f446168f2600d85a2a0582f1f8fcfd607884fe4c5c8c2403d230b4793006c5a540a84e0b) (d 46 qxX (d 18 (wyO 0x34143c4ccce4f4fe7c4c37931333133d3eb1f32a2f2f2b0aef4f8e7ad6ccf960a0a332a4a3ce0e9ab82231cfd1ee318c78f330fcc3c7c5cf1efe3df9084732938f02c3bdf27f1fcf9e8fa09092c9ff342b2f3711f3cfe2891e3c385928287e68a83ca1a4e91a08abf7e5fc9e13c4f13a9e9bc03ce172e7c339e9e392f8fbc373059f38b079872695c1016ef4e504090d49cf0fd61f85c2e970b9ebd3e99720c79e59a5963d863d3abd2092f01e11876af1ebf30bcc6718f1e8f4f000be7665d7e9e442d67190a94e08cc387f3f0f9cf1c79f083e9f26c334d28ba08047d5e9f46c34c9019a7f83f0fd8f0bcb362cf2f0bc2f9d80008d59b3d4db68eb7cec8203cc1a32203c4bbf9f131de4c4ccc4c7a7a9e9cc00011d4ccd3ad3bb3e9cc8100f9c8c0708f86888a04140c7a789e9d87609102ac49a2e076723bb8d898b4c53a14084d40d50fe1e2f2984c04052104484c129144e0f709e1004f00a1342e180de585d5410c1f4588a18c9922718bf2c93d1411401f3f89fd71353331e4f3c01e408e3e6bce3e7e813c8100f9c8c041490986c3772821e7a8604a4fcc2f319c63c7a3d3c002f9d9975fa79104f19c64293b9cb87e987e58b362c7af7c9d962e5c984e513263cc18f4eaf5831b403c118786f2666fd7ee0fbace542878f8b9e3dfc7bf11047ca4e3c0a0ce71f17efc5c4c3ccd4ca7b7444c27272f0ce7a78b372671fde5c301c7b1313a782017d5799f9e45e09df0274c8fd279e03c81f3e5c09c71e65d1cfd05e4102b0e0af74808a0301c9a23f73f5fab867861b4bd40b0371b8fc9774f52f9f3f78bd039e0b0732c73a381c82670441b8f4420a02309a08b222421080808a0890d0404f045fde2cd8b6c8e00e591ab0eef2f1cda667df8463052e5933e64bc0d48e3f8799c66c5c28be139e3c0e8df82c823e51f420881509de878121a2228843de3d59a78a0b24ba1303f71c2901e1fcb0ba7e63c3d8f358f9c01783d9c1edc6fe71851e8800c2132e170dc1197fa118f2f1f31fcf473f5f637fcf1010003f71300821a110bc6eaa24d) (d 13 qhV (d 65 (wyO 0x5333913460f473d02270f41e44c479d391f26025e475647d1811047177f3e263bc98999898f4f53c98f9800023a9af5a7767c98f990201f39180ea1fae3b77e722e0ba2e0bbcbd2f32038001e45d63b6cf69df9805c840f61ae0e323381f8de1d0521350985000e838f3d020c3ec1f11338c79e00f4f2684c65e83d5d3d1a1490054ff1fcf898ef15c999898f4f53d39800023a999af587767d3990201f39180e51ea93f3c8bc13be04e991fa4f780f0000f9f2e3c32ee7ba73f41790407b874cc07af77a1e9ef97e6713d31cc9ad3e660810ce338de279ebb9de518fbe66311447b974ac072899b1146e09fb7f17966c5ae5ef00e00023560fca5ecfb4efd04e4101fe3d19701b3bc9ecfe279333135c9ef103810121a982f905e67bd39fa24722423e6268656020a4668441ba79f1bf67e23c2389f2608f3cbc23cf4130313927af04f0c5ee8fdea0999187dc5c9ac08ce77a1e13cf8bf4e13c9a9a994f13e73020227272f2f5ee7bd0cf7ce644847dc5d3580f99e09fb7f1796ad592f0bde01c00046ac38a5ecfb4efd04e4101fe3d19701bb7d3d9fc4f26a6a649e13de2070202435307105e67bd39fa24722423e626865603e6bcf3e2fdf84f261e66a653c4f79088089c9cbca97b9ef4fbd2262423ee2e9ac07ccfba40450180e25) (wyO 0x210119a31c8789a39e9cbbfae1fcf1e7c78f3f4dcf1fe000270e5c9983467eaf9e3fc8203ee839c3eb8bd487db8e23fa41c8de107083a41c20ef41ea0f99070000063836239be6f9e7ca36d1bacfe641d00803e6d051c8cd8b2377ef50442308f5a99c9aa3202bb60e9cfa92a092fea8be030520530924d3a4da03808826d0fbe9f057b2405577261e7afc7eaf3c59b16baf2cfb00011ab0be6e6d333677967d9040f9a06211990e86f144b490780fe1cf2d017c040630100a107e61378e47e04fb2cd0bf287178f985dc8d021dbc6b4fabb8c63268c9e210fdda3df4f3293a023b3915f031400162a3890b0738522fa3c2e0c028450b052371e887a8a70e6fc3f2bc1f9e9dfc1645c30c4c8bc67bcc1870e2b20b6be2010840a011480502d10c81512a5000f55d58841404a40101b484641121a0623ecc3a0a426a130a001d07268e253c0c0bc37af1763312003f300031a452e44393008701a00c29f88f3d4554bc7ab0f1c1df122b5454c3f6887878b8804747727e1fb1e78b362cf2f0bc2f9d80008d59b3dcda6651d6f9d9040f9a0d88ea5af1eac39314d62e7004454b72cc6773923e200812334170dd5fafc3c80ed49709a701f42d1350b4e3ef90201caf980ae7f18e43a0de5ff7f1387c6e2f11dd9c500833b0df66ff93a20905b2d8ec362125032e1f8dcbf8bc17781758f2f3d14117e07c85fa3bf513491fe38602e9b9c99f5f9cf0d32c7f27d04004f8e8377e826105d73c70c05d2f7286412042204511101812484314121a07a4e3d0c84848e802036908c8224340c47c11923f8570476047443791ef80dc8a06e80fe634c1b7c7ed06ed5f06d03409091981006e3d)))))))) (wyO 0x171f201f89068fc1120783a1421e7880b95c87bf44ca48c22d7da34fd6196398f610da7a29bf2204888e0ee9d104245f9fe715c570de504bb04bb1449f0860d4732c5fb0fc0820a140cc6e35f8fc56b03cdbc0859f9e3c04521971310fe4781363c7e1f84b2c078db0082cf31e00125394415f11e027cf920be3f8d34c1bacd82f5329722ab92e1fd22a049971a1f8fc56b03c42d885a46143d1ef0cb89887f24c09f1ff8fc56b03c426c42d230a1e935e2e1315e4981299c50601f8d0425f0fb940711fd63f1c936af89201a078a1f))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,r12⟩⟩,⟨⟨r13,r14⟩,⟨r15,⟨r16,r17⟩⟩⟩⟩⟩,⟨⟨⟨⟨r18,r19⟩,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩⟩,⟨⟨⟨r27,r28⟩,⟨r29,r30⟩⟩,⟨⟨r31,r32⟩,⟨r33,⟨r34,r35⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r36,r37⟩,⟨r38,r39⟩⟩,⟨⟨r40,r41⟩,⟨r42,⟨r43,r44⟩⟩⟩⟩,⟨⟨⟨r45,r46⟩,⟨r47,r48⟩⟩,⟨⟨r49,r50⟩,⟨r51,⟨r52,r53⟩⟩⟩⟩⟩,⟨⟨⟨⟨r54,r55⟩,⟨r56,r57⟩⟩,⟨⟨r58,r59⟩,⟨r60,⟨r61,r62⟩⟩⟩⟩,⟨⟨⟨r63,r64⟩,⟨r65,⟨r66,r67⟩⟩⟩,⟨⟨r68,r69⟩,⟨r70,⟨r71,r72⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBca {zF zH zP zPay zQ zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zm zo zpi zs zth zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:zmo za zh zo zy)
 (r8:wsP zth zo zg)
 (r9:(zm>=0))
 (r10:zoz zm zth)
 (r11:zor zm zi zk)
 (r13:(zy>=0))
 (r14:(zy<=1))
 (r15:(zF>=0))
 (r16:(zF<=1))
 (r17:(zzd>=0))
 (r18:zmx zo zd zF)
 (r19:wsP zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))
 (r21:zFV zm zth zi za zR)
 (r22:zrv zo zg za zR zth zm zQ)
 (r23:zlZ zpi za zi zm ze zh)
 (r24:wlq zpi zT)
 (r25:((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\((4*zs)<=(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))))
 (r28:(zg>=0))
 (r29:(zg1>=0))
 (r30:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))
 (r37:zHk zT zk zi)
 (r41:((zg>0)->(((zm+zi)-ze)<=(za+(2*zQ)))))
 (r42:(zyy>=0))
 (r44:zA8 zX zk zH za zR)
 (r46:ztz zU zo zg zT za zR)
 (r47:zuJ zZz zo zg zyy za zR)
 (r48:zr4 zX zY)
 (r49:zqB zU zZz zY)
 (r55:(zd<=zP))
 (r56:((zP+zd)>=0))
 (r58:qlA zg zi zR zth zm zh zP)
 (r61:(((zR-zT)%4)=0))
 (r62:(((zR-zT)-((zR-zT)%8))<=zPay))
 (r80:qen zP zd zg zzd zg1 zyy)
 (r82:((zg1%2)=0))
 :0<=(((((((((0+(2*zk))+((-1)*zs))+(1*za))+(1*zd))+((-1)*(za%2)))+(7*zi))+(1*zP))+(2*zT))+(1*zPay)):=by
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
  let zmx10:ℤ:=(max (0) (zth-zdq0-zh-0))
  let zdq11:ℤ:=((1+zmx10)/2)
  let zdq12:ℤ:=((zR-zT)/4)
  let zdq13:ℤ:=((zR-zT)/8)
  let zdq14:ℤ:=((zg1)/2)
  let zdq15:ℤ:=((za)/2)
  exact uCl4 (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=zU) (x7:=zX) (x8:=zY) (x9:=zZz) (x10:=za) (x11:=zd) (x12:=zdq0) (x13:=zdq11) (x14:=zdq12) (x15:=zdq13) (x16:=zdq14) (x17:=zdq15) (x18:=zdq3) (x19:=zg) (x20:=zg1) (x21:=zh) (x22:=zk) (x23:=zm) (x24:=zmx1) (x25:=zmx10) (x26:=zmx2) (x27:=zmx4) (x28:=zmx5) (x29:=zmx6) (x30:=zmx7) (x31:=zo) (x32:=zpi) (x33:=zs) (x34:=zth) (x35:=zy) (x36:=zyy) (x37:=zzd)
   wn2
   om5
   wvW
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zas
   zjt
   zaL
   zAh
   zkI
   zaD
   wst
   zbl
   woX
   wug
   wuf
   zdj
   zhH
   zbE
   wxG
   wxy
   wzY
   wpE
   zil
   om2
   om2
   om0
   r5
   (wnt r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   r13
   (om3 r14)
   r15
   (wjE r16)
   r17
   (om9 r18)
   (wku r18)
   (om4 r19)
   (om1 r19)
   (wxU r20)
   (zkD r21)
   (wjR r22)
   (zCm r23)
   (wz1 r23)
   (wjo r24)
   (woW r25)
   (zgC r25)
   r28
   r29
   (wyN r37)
   (zsV r41)
   r42
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wkB r46)
   (wj8 r47)
   (zca r47)
   (wvG r48)
   (wnT r49)
   (wrE r55)
   (zkQ r56)
   (wx8 r58)
   (zg0 r61)
   (zt1 r62)
   (wrO r80)
   (zkJ r80)
   (zKi r80)
   (ww9 r82)
   (by clear*-no;omega)
   om6
   (by clear * -;omega)
   om8
   (by clear * -;omega)
   qbm
   qKy
   (by clear * -;omega)
   (by clear * -;omega)
   jfU
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   zlm
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   qsk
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
  let zmx10:ℤ:=(max (0) (zth-zdq0-zh-0))
  let zdq11:ℤ:=((1+zmx10)/2)
  let zdq12:ℤ:=((zR-zT)/4)
  let zdq13:ℤ:=((zR-zT)/8)
  let zdq14:ℤ:=((zg1)/2)
  let zdq15:ℤ:=((za)/2)
  exact uCl5 (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=zU) (x7:=zX) (x8:=zY) (x9:=zZz) (x10:=za) (x11:=zd) (x12:=zdq0) (x13:=zdq11) (x14:=zdq12) (x15:=zdq13) (x16:=zdq14) (x17:=zdq15) (x18:=zdq3) (x19:=zg) (x20:=zg1) (x21:=zh) (x22:=zk) (x23:=zm) (x24:=zmx1) (x25:=zmx10) (x26:=zmx2) (x27:=zmx4) (x28:=zmx5) (x29:=zmx6) (x30:=zmx7) (x31:=zmx8) (x32:=zmx9) (x33:=zo) (x34:=zpi) (x35:=zs) (x36:=zth) (x37:=zy) (x38:=zyy) (x39:=zzd)
   wn2
   om5
   wvW
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zgi
   zha
   zki
   zdr
   wrT
   wqV
   zde
   zbl
   woX
   wuf
   zdj
   wrx
   wqM
   wrx
   wqM
   zhH
   zbE
   wxG
   wxy
   zwl
   wzY
   wpE
   zil
   om2
   om2
   om0
   r5
   (wnt r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   r13
   (om3 r14)
   r15
   (wjE r16)
   r17
   (om9 r18)
   (wku r18)
   (om4 r19)
   (om1 r19)
   (wxU r20)
   (zkD r21)
   (wjR r22)
   (zd7 r23)
   (wjo r24)
   (woW r25)
   (zgC r25)
   r28
   r29
   (wuc r30)
   (wrY r30)
   (zdl r30)
   (wrj r30)
   (wyN r37)
   (zbB r41)
   r42
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (wvG r48)
   (wsB r48)
   (wsd r49)
   (wnT r49)
   (wrE r55)
   (zkQ r56)
   (wx8 r58)
   (zg0 r61)
   (zt1 r62)
   (wrO r80)
   (zkJ r80)
   (ww9 r82)
   (by clear*-no;omega)
   (by clear * -;omega)
   om6
   zdw
   qsk
   qbm
   (by clear * -;omega)
   xLc
   wy4
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   qKy
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   xwk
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
  let zmx9:ℤ:=(if 0<zg1 then 1 else 0)
  let zmx10:ℤ:=(max (0) (zth-zdq0-zh-0))
  let zdq11:ℤ:=((1+zmx10)/2)
  let zdq12:ℤ:=((zR-zT)/4)
  let zdq13:ℤ:=((zR-zT)/8)
  let zdq14:ℤ:=((zg1)/2)
  let zdq15:ℤ:=((za)/2)
  exact uCl6 (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=zU) (x7:=zX) (x8:=zY) (x9:=zZz) (x10:=za) (x11:=zd) (x12:=zdq0) (x13:=zdq11) (x14:=zdq12) (x15:=zdq13) (x16:=zdq14) (x17:=zdq15) (x18:=zdq3) (x19:=zg) (x20:=zg1) (x21:=zh) (x22:=zk) (x23:=zm) (x24:=zmx1) (x25:=zmx10) (x26:=zmx2) (x27:=zmx4) (x28:=zmx5) (x29:=zmx6) (x30:=zmx7) (x31:=zmx9) (x32:=zo) (x33:=zpi) (x34:=zs) (x35:=zth) (x36:=zy) (x37:=zyy) (x38:=zzd)
   wn2
   om5
   wvW
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zgi
   zha
   zki
   zdr
   wrT
   wqV
   zde
   wst
   zbl
   woX
   wug
   wuf
   zdj
   wqM
   zhH
   zbE
   wxG
   wxy
   zwl
   wzY
   wpE
   zil
   om2
   om2
   om0
   r5
   (wnt r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   r13
   (om3 r14)
   r15
   (wjE r16)
   r17
   (om9 r18)
   (wku r18)
   (om4 r19)
   (om1 r19)
   (zkD r21)
   (wjR r22)
   (zLe r23)
   (zd7 r23)
   (wjo r24)
   (woW r25)
   (zgC r25)
   r28
   r29
   (wrj r30)
   (wyN r37)
   (zbB r41)
   r42
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (zca r47)
   (wvG r48)
   (wwh r48)
   (wsB r48)
   (wsd r49)
   (zkS r49)
   (wnT r49)
   (wrE r55)
   (zkQ r56)
   (wx8 r58)
   (zg0 r61)
   (zt1 r62)
   (wrO r80)
   (zkJ r80)
   (zKi r80)
   (ww9 r82)
   (by clear*-no;omega)
   om6
   (by clear * -;omega)
   xLc
   zdw
   (by clear * -;omega)
   qKy
   jl8
   qbm
   qsk
   (by clear * -;omega)
   ju6
   (by clear * -;omega)
   (by clear * -;omega)
   zlm
   zg4
   (by clear * -;omega)
   (by clear * -;omega)
   om8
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
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(min (zdq0) (zth-zm))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx5:ℤ:=(max (za+3*1) (zmx4))
  let zmx6:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx7:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zmx8:ℤ:=(if 0<zg then 1 else 0)
  let zmx9:ℤ:=(if 0<zg1 then 1 else 0)
  let zmx10:ℤ:=(max (0) (zth-zdq0-zh-1))
  let zdq11:ℤ:=((1+zmx10)/2)
  let zdq12:ℤ:=((zR-zT)/4)
  let zdq13:ℤ:=((zR-zT)/8)
  let zdq14:ℤ:=((zg1)/2)
  let zdq15:ℤ:=((za)/2)
  exact uCl7 (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=zdq0) (x9:=zdq11) (x10:=zdq12) (x11:=zdq13) (x12:=zdq14) (x13:=zdq15) (x14:=zdq3) (x15:=zg) (x16:=zg1) (x17:=zh) (x18:=zk) (x19:=zm) (x20:=zmx1) (x21:=zmx10) (x22:=zmx2) (x23:=zmx4) (x24:=zmx5) (x25:=zmx6) (x26:=zmx7) (x27:=zmx8) (x28:=zmx9) (x29:=zo) (x30:=zpi) (x31:=zs) (x32:=zth) (x33:=zy) (x34:=zyy) (x35:=zzd)
   wn2
   om5
   wvW
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zgi
   zbn
   zfj
   wyF
   zj4
   wyR
   zbl
   woX
   wug
   wuf
   zdj
   wrx
   wqM
   qIy
   qcx
   zOc
   (by clear * -;omega)
   wzY
   zil
   om2
   om2
   om0
   r5
   (wtJ r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (wxN r11)
   r13
   (om3 r14)
   r15
   (wjE r16)
   r17
   (om9 r18)
   (wku r18)
   (om4 r19)
   (om1 r19)
   (wum r21)
   (wjR r22)
   (qqs r23)
   (wzG r23)
   (wjo r24)
   (woW r25)
   (zgC r25)
   r28
   r29
   (wuc r30)
   (wrj r30)
   (wsT r37)
   (wws r41)
   r42
   (wrE r55)
   (zkQ r56)
   (qci r58)
   (zg0 r61)
   (zt1 r62)
   (wrO r80)
   (ww9 r82)
   (by clear*-no;omega)
   xLc
   om6
   (by clear * -;omega)
   (by clear * -;omega)
   xHe
   zdw
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   qFE
   xic
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   wy4
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(min (zdq0) (zth-zm))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx5:ℤ:=(max (za+3*1) (zmx4))
  let zmx6:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx7:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zmx9:ℤ:=(if 0<zg1 then 1 else 0)
  let zdq12:ℤ:=((zR-zT)/4)
  let zdq13:ℤ:=((zR-zT)/8)
  let zdq14:ℤ:=((zg1)/2)
  let zdq15:ℤ:=((za)/2)
  exact uCl8 (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=zdq0) (x9:=zdq12) (x10:=zdq13) (x11:=zdq14) (x12:=zdq15) (x13:=zdq3) (x14:=zg) (x15:=zg1) (x16:=zh) (x17:=zk) (x18:=zm) (x19:=zmx1) (x20:=zmx2) (x21:=zmx4) (x22:=zmx5) (x23:=zmx6) (x24:=zmx7) (x25:=zmx9) (x26:=zo) (x27:=zpi) (x28:=zs) (x29:=zth) (x30:=zy) (x31:=zyy) (x32:=zzd)
   om5
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zgi
   zbn
   zfj
   wyF
   zlV
   zj4
   wyR
   zbl
   woX
   wug
   wuf
   zdj
   wqM
   wzY
   zil
   om2
   om2
   om0
   r5
   (wtJ r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (wxN r11)
   (om3 r14)
   r15
   (wjE r16)
   r17
   (wku r18)
   (om4 r19)
   (om1 r19)
   (wum r21)
   (wjR r22)
   (qqs r23)
   (wzG r23)
   (wjo r24)
   (woW r25)
   (zgC r25)
   r28
   r29
   (wrj r30)
   (wsT r37)
   (wws r41)
   r42
   (wrE r55)
   (zkQ r56)
   (zg0 r61)
   (zt1 r62)
   (wrO r80)
   (ww9 r82)
   (by clear*-no;omega)
   om6
   zdw
   xic
   (by clear * -;omega)
   qFE
   zlm
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
end ProximityPrize.SubmissionBinaryLower.uhf
end
section
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open ubP
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev zkB:=(s 6 12 3 0x83f04005e)
private abbrev zdh:=(uAF 0x42142c07290500cd)
private abbrev zEL:=(jU 18193046 0xe0c85e8e8ffe347902866b478a0500beae0c0be895a106694b8347060e0c9f0a021428bd3b828678be88a468508f)
private abbrev zZw:=(uA 0x9e685c)
private abbrev zM7:=(jU 17146515 0x3d781eb8a1787effe0fbcafbc21fc05fcdcbc273c30bd27ac62cc67280728b0bd88311cbd07291f)
private abbrev zkT:=(jU 18127512 0xf8a8e471e7f84b2a5842803e57290805b47fb07291c85faa0a17683b50143fe5aa695ca4f050f4c0e487)
private abbrev zUS:=(jU 12817169 0xaf8b823aff1aa6a9aa3c0e04eba104baae6b8ae1f2627043f6a87)
private abbrev zhY:=(uAz 0x839a98ee6)
private abbrev zSv:=(jU 14916372 0x207d862fffc7f5fe52c12a02074a463901ff2081c01ff20487869f40007e0029bfd1)
private abbrev zEP:=(uA 0x8c7b5d)
private abbrev qkg:=(s 5 17 15 0x5699264855a625c61569841080554107d007a0e28c2620fad34cc93d718d147a)
private abbrev zJy:=(jU 13900563 0x2bfab03a7f8692112692440264af20215f4af2575d313d618ac0ac15d8450f)
private abbrev zMk:=(jU 10656404 0x8a042e35fc28c82a24a0018a204130500a5f13ee6733554cbf)
private abbrev zE8:=(uB 0x5111498)
private abbrev qtS:=(s 6 12 4 0x80041207c059)
private abbrev zXM:=(uB 0x591008a)
private abbrev zQU:=(uBT 0x401028d35205808024310c4c0)
private abbrev zyU:=(uHV 0x200611cb11da41044970c63)
private abbrev zT3:=(uHW 0x866b41514040416344)
private abbrev qbO:=(jU 7379725 0xadfe3f2906731023c9f01041)
private abbrev zXp:=(uCN 0x204b220a290c404112d30c3)
private abbrev qpq:=(jU 10719893 0x2d593fe4ff880d0a7ff47c5a1fb13f6609fe4614850147d13824beafc9c1b3c14605)
private abbrev qgw:=(jU 11737749 0xafff72c0afcc0b0014298128d04a240286711c22ace4f2cded334329d2b7)
private abbrev zO2:=(jU 11670176 0x9ff263ff1ec7e42bfa22c5878802b472ad289a8233552b0a0f0fa187030b20fe5e43c19d03766a9179)
private abbrev zYP:=(s 7 14 4 0x200c08680440cc)
private abbrev zMO:=(jU 10656288 0x49ffedf9ea7a7f040e8748498223e0fa762b0814278020673800ce40723fa5c3a761c2877606c865644c1)
private abbrev zJH:=(jU 10689058 0x4bffebf92d3e7f8243b0ec84b8251e7024bb354951213b013e0d41c87f934de4693b354671245711decd60c03578811)
private abbrev zV2:=(uKa 0xeffb0d0e8a0e6fe19959890cc4074084c544a5074025047567c7e7622883a63a8768eecf1d4)
private abbrev zMJ:=(jU 7379726 0x220adfe3f2906731023c8f11041)
private abbrev qpL:=(jU 7379846 0xcff025c2021f)
private abbrev qm7:=(jU 11737746 0x2310af3f7ff07a9e4298a35a469592aac8823f058a0281553829f)
private abbrev qoY:=(d 34 (d 69 (uKD 0x8224a22183284061216345232aac4085417a) (uEj 0x8224a2218329a1216345232aac4087ba)) (s 5 11 17 0x3022490089030048648413c011c2bb495400618c006341a))
private abbrev qd7:=(jU 5249684 0x254235418cc0880ebc3494f63d1ec15dabe303af4dd7)
private abbrev zWC:=(uAO 0x149432051698)
private abbrev zHj:=(uT5 0x9273cdd8bff81e324c791e790a17c6ecc488933e57766240998934e1257bafc49131)
private abbrev qng:=(uRM 0x24fff6fcf4fc029fc103a1d2126088f83e9d8ac20509f4339c006720391fd2e1d3b0e143bd7c865644c1)
private abbrev zGA:=(jU 11737750 0x2bfffcafcc0b0014298128d04a240286711c22ace258fcb37b4cd0ca749169f)
private abbrev zJC:=(uH5 0x37ff7fe7297fc18b8bad81a3682ab8f3a39113c8fa319d28f613613b8f3969295919d1bf613)
private abbrev zGg:=(jU 6327047 0x7e84460060923d)
private abbrev zWM:=(jU 10656284 0xca88fff2fcc53cbf8104422624771c4e45220a5c5ca117200c090088c4642e508eb6ee04)
private abbrev zHp:=(uUc 0x3fffff1ffe6fd6fc0fc5ec0f522432444429c8e888a6009fcdfb5385f9148a201a9a201489482fb448e49829f57e77442351)
private abbrev zG6:=(uU 0x9da31044720900c49b)
private abbrev zow:=(uBe 0x2083c499)
private abbrev zuT:=(uE 0x9c404f7a6e)
private abbrev zx2:=(uA 0xad7a70)
private abbrev zBj:=(s 7 11 3 0x1188478aa)
private abbrev qek:=(jU 7412615 0x3f3f9d04053855df657)
private abbrev zzC:=(uGY 0x2281e47a)
private abbrev zqo:=(uB 0x56528a9)
private abbrev zAn:=(s 7 12 4 0x8004250817f5)
private abbrev zqd:=(uG 0x74259066059)
private abbrev qd8:=(jU 9513738 0x3fe50fde0a0783436c30075df1b)
private abbrev zHB:=(s 7 13 5 0x100540b036c10072a)
private abbrev qdZ:=(uCN 0x8047951308300239948717)
private abbrev zHI:=(s 6 12 4 0x80622707c078)
private abbrev qeP:=(uEC 0xc797)
private abbrev zUe:=(s 7 13 7 0x401100f04b808823010072a)
private abbrev zwn:=(s 7 13 4 0x80310541220f5)
private abbrev zDz:=(jU 8465162 0x1ee0fbb32067f0c13dc04c0d5)
private abbrev zAj:=(s 7 13 6 0x200105d4048204168803)
private abbrev qga:=(s 6 9 16 0xd4a1c8f0162c1983004091502a361a021e46)
private abbrev qsK:=(jU 9513738 0x7fea33f8600e7e081fc04c0d5)
private abbrev wwK:=(uG 0x73261c08319)
private abbrev zhv:=(uCN 0x80479592c83002399c8317)
private abbrev zmj:=(s 7 13 5 0x100540b0248e900ab)
private abbrev zi9:=(uBl 0x28040123)
private abbrev zdD:=(uBl 0x2874011e)
private abbrev zkV:=(uLr 0x93c055bbff571477fd062b99b3b0cee98893cf92a1565f2339aba7001560ce63a210c057bc7e9b106f3398b9fdd6)
private abbrev zfs:=(jU 3189642 0x3c7f8799141529f0a0db)
private abbrev zpH:=(uA7 0xb6a017681)
private abbrev ziq:=(uB 0x5b97681)
private abbrev zjI:=(uK 0x9f7e4a447a43)
private abbrev zhs:=(s 7 13 5 0x1005432823010072a)
private abbrev zst:=(s 6 12 5 0x8054293bb04c06b)
private abbrev zpM:=(jU 10721939 0x5e33fc67112208c8db12c81428a54ba5224694c397333f367a55bf3382bf)
private abbrev ztJ:=(s 6 11 6 0x2030730981408f85b)
private abbrev zcw:=(s 7 14 5 0x2001203101b03700ab)
private abbrev zqJ:=(uA0 0x127402a8b44348a2904a2)
private abbrev zqb:=(jU 5317392 0x17d7ce839950cefe0cf0ab3c18f39a268a2)
private abbrev zzW:=(uOm 0x33f0cfeaf097e04f88e1bce3ba759e68086709e604f88019c74a2f4d225074829152b9dd4829533f7f)
private abbrev zvE:=(d 157 zBj (uRx 0x8ffe897f0b92710625c7e0cfe4ce5b5740e35c938831ae66c8e5d031af028c340a1145047d3c995ca0142ba353862))
private abbrev zjH:=(uIH 0x1064023a5611004592c83002399c8317)
private abbrev ztj:=(s 6 12 7 0x80440780e07c81e0403aa)
private abbrev zlr:=(uLj 0x5048c206072989420484)
private abbrev zve:=(uIH 0x1064023a561100451308300239948717)
private abbrev wz5:=(jU 9507594 0x7fd5c6982f0e3fc81ef62c657)
private abbrev zuA:=(jU 9513738 0x7fd23d8985b4ff801c1b45fd7)
private abbrev wyC:=(s 7 13 6 0x200101a061202416c803)
private abbrev zjp:=(jU 8463117 0xf70fbe6446171257f362543061e1bf)
private abbrev zbr:=(uBl 0x2964011e)
private abbrev zm1:=(jU 5315337 0xfe0b6d17c350671870df)
private abbrev ztS:=(s 7 13 5 0x100540b0240102774)
private abbrev znp:=(jU 5315343 0x3f31001cefd30d760813c15c4bc30bf)
private abbrev zdO:=(jU 5315340 0xfe001db45f60813c15c4bc30bf)
private abbrev zs2:=(s 6 11 6 0x2030422601303805b)
private abbrev zkE:=(uZA 0xf94b1001cdfdb24f60813c15c4bc30bf)
private abbrev zit:=(jU 7412615 0xfc6f7f3a08087bdf657)
private abbrev zum:=(s 6 13 8 0x406c00421607d7e70190082054)
private abbrev zdP:=(jU 5317388 0xfb0011a2fcc0848a0b9ff0617f)
private abbrev zaC:=(jU 9503499 0xffac1fc26030b890a01b0207c017)
private abbrev wxL:=(jU 9503498 0x7fd04021057890a01b0207c017)
private abbrev zk1:=(jU 9503498 0x7fd0402100807cd890a01b4417)
private abbrev ztP:=(uBT 0x35c8eb1631018843a31b1a483)
private abbrev ztp:=(uCe 0xc2a1e6c41c4c20d24340208804e)
private abbrev zut:=(uAO 0x10d64af10085)
private abbrev zdR:=(jU 5315343 0x3e504c00753f60813c15c4bc3031ca7)
private abbrev zcz:=(jU 8465163 0xc77fc000106bf140641c55a17)
private abbrev zt3:=(jU 4236169 0x763bd0bde238bfc1321)
private abbrev zyl:=(jU 17144590 0x323fe576fa8c8d67a9b230c8ec2a4c059d91532056e0a71d24389ebdbf64577)
private abbrev ztb:=(jU 5319437 0x3ecf9801071b53f02490a4ed60357)
private abbrev zpI:=(uA0 0x10e4012124a59c9049881)
private abbrev zwv:=(uRQ 0x6ff9bff22023db6c41361bb0c491c61711e9044ae8922be9562413eb2b9097b94f5890bf)
private abbrev zqs:=(jU 14981787 0x13fff50d0333b4fb10c93e13f61f343c0210a3b0410e5743933175252212193e44aa1421a3d120108685cef22121a7d422a11)
private abbrev zx3:=(jU 9505546 0xff3fe8510915f130a411d042f)
private abbrev zpt:=(uB 0x541048b)
private abbrev zk3:=(uA 0xb94957)
private abbrev ztW:=(uI 0xa3465a5b)
private abbrev zmm:=(uB 0x5390090)
private abbrev zmE:=(s 6 11 3 0x1059f685d)
private abbrev zz1:=(jU 10686997 0x17fee41665458f107b01820ac8b03d80c1bc0268d36ec094bb018769ab)
private abbrev zxW:=(jU 9542294 0xacbfdd2234a09280108c3811819600182b0e5200266704f)
private abbrev ztf:=(jU 15964703 0xcc08bfd4f085ff51c058009f88e42d1dda471be77c17a4f044a88a78b35be55d038009f8aeaec0833ebd710e288912008b9)
private abbrev zCu:=(uI 0x886b426d)
private abbrev zv7:=(s 6 12 4 0x80041207b058)
private abbrev zpO:=(s 7 14 5 0x20024014845020c798)
private abbrev zk5:=(d 104 zv7 zpO)
private abbrev zBd:=(uAF 0x4d10481231048061)
private abbrev zqO:=(uYF 0xc64f273ee37fb0e40e60819c53509339301760b29355830a03f16313123f13f23ce01265046af311)
private abbrev zsB:=(s 7 13 4 0x8062114106798)
private abbrev zmQ:=(s 7 13 3 0x41081000a0)
private abbrev zEY:=(jU 18223760 0x392ff392ff474421c94b928e4b004c870805099fc4546977ddd524aa497cfe37aa49)
private abbrev znt:=(uFC 0x1d2478882fdbfec4042203339226e60a44c245229ac2a03229b0226e678ab8496351)
private abbrev zp4:=(uPc 0xafeb3ffc8c0a89510aa7ce3afb15580b0b78cf29e69ce39c904a40b9a3ea08fbf583244e1fa73)
private abbrev zps:=(uB 0x5410093)
private abbrev zud:=(uL 0x3752)
private abbrev zKU:=(d 96 (jU 14916250 0x26bfa0f7ec40e80026a409a83c85c4319127881045a3291f9811006b681ad9103cc18208110c1951a7f98ea1) (d 100 zmQ (uUT 0x4d7edeff620740026a41350790b8863224f1021168ca47e6044035b41ad9103cc18208110c1951a7f98ea1)))
private abbrev zAG:=(jU 13834903 0x67e1fff47d40099204c8310b100c53f49e17881191a95c1b140d8b60313609e02969f60711)
private abbrev zE0:=(uKY 0x7bf1effe103a00135209a83c85c431913e64e45c808108b465279100d6d06b6dc86a3724f0c62051a7dc8ea1)
private abbrev zyT:=(uQ3 0xa47f90fdcfef07000402990d5495d59090cc1ccd03f442e642199d356f3171)
private abbrev zL3:=(d 95 (jU 11801234 0x43fb72eb0188a22cc5a064281eededc8146847610361e6025e71dcc0423d180d) (jU 11735698 0x9cf1eb91a7436c242653402091e407239a030fd8cd45bd850036d))
private abbrev ziR:=(uL 0x2de4)
private abbrev zvY:=(uE 0xa352464065)
private abbrev zmF:=(uI 0x8171426f)
private abbrev zxa:=(uI 0x97416c60)
private abbrev zqi:=(uE 0xba4640485c)
private abbrev zqq:=(jU 7377796 0x7f28d907f)
private abbrev wyM:=(s 7 13 3 0x41201000a1)
private abbrev zxK:=(jU 12819088 0x67fc67fcfd98b30ce030491b430e3dd1e6020a5d097da19857a16)
private abbrev wo5:=(uPc 0x27f8d7fd874eff8ff02664d1c3a083f020f0107bfb6638441f2e81d1f52ea4163d1c0391d5a8e374be163e)
private abbrev wp7:=(uAF 0x4949a82409188065)
private abbrev zCE:=(uG 0x10036904804f)
private abbrev zFt:=(jU 13867544 0x2ff10ffb3e73c6780b10622dbcfa0f01ea0938260ed4f8a404860cba065d477f269e909223c76)
private abbrev zqU:=(uA0 0x1835b21912c920104808e)
private abbrev zlk:=(uU 0x929109082441009c56)
private abbrev zpz:=(jU 13867547 0x9fe35ff61e7bfe3fc09993470e820fc083c041efed9891107cba0747acb59058f44a7ab5126fc020840127e163e)
private abbrev zxq:=(jU 11737749 0x5f887f639a629804200846f1d0300d241100e2c8876c9513f889921d16)
private abbrev zsP:=(uAc 0x2485aaa9049880)
private abbrev zgK:=(uBe 0x20132497)
private abbrev zRE:=(jU 11737749 0x5f887f619a629804200845f0d03005a81100e2d0836d14b3f889a21cb6)
private abbrev zN1:=(jU 17144467 0x190ff7accd908b2110b8246801293fa5e9e5accb5993593d66590c56e27c7897dfd1adc578f16)
private abbrev zLS:=(d 107 wyM (jU 12819088 0x67fc67fcfd98b30ce030491b430e3dd2f052e847e60da19857a16))
private abbrev zBR:=(d 106 zLS (jU 14948885 0x31ff9735c71c713f5a731d10756b9cb9c9ccf9c92c810bbf500504f333f223a76f505f336))
private abbrev zLC:=(jU 18225808 0x392ff1c97f9fb928b928725801308e1005094fe19518aefa3d5256ea928a2073f86a20e7)
private abbrev zRR:=(uL 0x3c57)
private abbrev zFg:=(jU 18190991 0x36cff36cff3fb64ed900db382b8a7a01957a80f44c7db23bad1525efd407bad73)
private abbrev zLz:=(d 107 wyM (jU 13869714 0x40fe19ffb99099002064946d46083191f4809e49a19ab1eb6a34869ae1e6))
private abbrev zXG:=(jU 7373446 0x7fc952e30093)
private abbrev zIv:=(d 106 (d 107 wyM zxK) (jU 12819092 0x19ff79cd98b3118248da18706610d1e60209df39a12fb433039d3386737a16))
private abbrev qjn:=(jU 5350158 0x7cda5fe6e02025ea45e9e240020d20)
private abbrev qxr:=(jU 10590990 0xffe343c9f4e3c490e8b8cfc900203790)
private abbrev qij:=(jU 16024084 0x2fffdefe1bf84f25a68ca8038801654dc6438a4112dd7e05fa4d273f0e9a32d05c675facd26)
private abbrev qnj:=(uM 0x448d863)
private abbrev qhG:=(jU 7383815 0x3f981e459f0030093)
private abbrev zXW:=(jU 14975507 0xc3fe187fdd86161830e01f952630f0774e16084a092a058949884a8498c589162d266)
private abbrev qrA:=(d 106 zqq (d 107 wyM (jU 11700760 0x4fdafeff87f0839130baa0c1b56142cc01d62c70b35d8506d280022a242cc01d6bd8d)))
private abbrev qc1:=(uU 0x94a250846201009897)
private abbrev zJB:=(jU 18190991 0x6d9fe6d9fe7f6c9db201b6705714f4032af501e898fb64ba92d6eb43fd407bad73)
private abbrev qrT:=(uB 0x57d008b)
private abbrev qjN:=(uRL 0x22841184625c072d8141d0d709cf)
private abbrev qxg:=(uRL 0x22841185621c072d8141d0d709cf)
private abbrev zLB:=(uIF 0xe01a9a0846d574141d20)
private abbrev zOo:=(uB 0x5490e9c)
private abbrev qq8:=(jU 18191118 0x3ad8bf6cff36cff1fdb276c806d9c15c53d00cabd403d131f6c4ba927bf5083)
private abbrev qw8:=(jU 17105432 0x1e7587bfc26ffef7586eb00f6002c4379c6f251e451c4a3941c2e1279d5602ac3083f9041fc8d721aec37ceab095641ae6)
private abbrev qjv:=(uM8 0x10491d974010720880)
private abbrev qw9:=(uEY 0xf3f1faf07fc1fb31303233b4f4f4747b3f702020f1f17275772b51fc722227f)
private abbrev JCA:=(d 107 wyM (uEF 0x35c74cceae14382ff17fecd7d91891805b59a6b99487a91f8c789a30b0ff5c8a1c9439c52c562d29c349535f9aea7ea0))
private theorem zwW {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) -> False) (r:known c (follow g i true) -> False) (h:known c g):False :=
 (choose h i).elim l r
private def VXc : RArray Formula := (efBF (l jVic) (l (q VX4)) zpo (l (q (jVa~wt1~wh6))) (l (o zNd (q (jVy~wsb~wkY)))) (l (q (jV1~jVI))) (l (q (jV1~wh6~jVz))) (l (o (q (jVt~jVN)) (q (jVt~wkY~jVu)))) zgQ (l (q (jV0~wkY~jVI~jVB))) (l (o zuZ (q (jV4~wh6~jVN~jVD)))) (l (q (zTL~wlj))) (l (q (jV4~woi))) (l (q (wf0~qdW))) (l (q (wf0~wt1~jVD~jVv))) (l (o (q (whp~qz8)) (q (whp~wsb~jVB~jV9)))) (l jsK) (l (o (q (whJ~jVB)) (q VMh))) (l (q (jVX~wir))) (l (q (qRB~whA))) (l (q VUa)) (l (q (jVw~jVf))) (l (o (q xCf) (q (jVd~jVp)))) (l (q (jVB~wiI))) (l (q (qkR~wiA))) (l (q (zrb~zyb))) (l (q (xhA~wiR))) (l (q (a (v 7) wjq))) (l jVid) (l (q (qnb~wlm~wkZ))) (l (q (a zrb (m (-32) jVh)))) (l (q (a Xcs (m 64 jVS)))) (l (q (jVf~zRM))) zrI (l (o zGM (q (jV5~whr)))) qHq wvA (l (q (jVB~jVv~qeE~wjH))) (l (q (VST~zy6~whZ))) (l (q (wh6~whF~wk7))) (l (q (Vwz~wmX))) zoO (l (q (jVz~qtR))) (l jVie) (l (q (jVm~jVa))) qCw VAT qo9 (l (q (wgG~wf1~jVj))) (l (q (a (whF~wgh) (v 0)))) (l (q (xSJ~wpd))) (l (o (q (wh6~jVz~jVN)) (q (wh6~jVz~jVD~wi6)))) (l (q (jV1~jVB~wkl))) (l (q (a (a (a (VZB~jVB) (v 4)) jVO) (v 3)))) (l (q VWi)) (l (q (jHS~zh7))) wv8 (l (q (jVX~wir~jVj))) (l (q (a (jVm~whA) (v 0)))) (l (q (a (v 5) jVV))) (l (o ziO (q (VHB~wj3)))) xr2 (l (q (wi5~jVs~wgg~wtN))) (l (q (wiD~jVV~wfP~wur))) (l (q (wf8~whF~wk7~jVX~wgg~wtN))) (l (q (wgA~wgG~wmX~jVm~wfP~wur))) (l (q (a (a (a (a (a (v 6) whF) wk7) jVE) jVB) wkl))) (l (q (a (a (a (jVQ~wgG~wmX) (v 5)) jVD) wi6))) (l (q (a (a (a (a (a (v 9) whF) jVR) wpe) jVB) (v 4)))) xDb xNy xt6 xqE xsZ (l (q (a (jVJ~zdo) (v 1)))) (l (q (Frr~qMU~zYA~jhD~jhx~wiA~wng))) (l (q (zq2~xpi))) (l jVsC) (l (o (q (a (a (a (v 7) wjq) (v 8)) wia)) (q (Fal~jVU~wpe~wjS~wia)))) (l (q (FPd~xqK~jVJ~zy6~wng~wi6~zrw))) (l (q (a (a (a (a (a (a (a (a (m 12 jVV) qMU) (m (-10) wgW)) zsX) wiA) wrt) wi6) (v 5)) zrw))) (l (q (a (a (a (a (a (jVsD~VXf~jEh) (m 24 wgG)) (m 34 jVK)) zOS) xp6) (m 32 wia)))) (l (q (jZx~wxt~xN0~wgG~wiA~wph~zrw))) (l (q (FPd~xqK~qoC~wiA~wng~wi6~zrw))) (l (q (jZx~qZO~xqK~VwA~qGQ~zzg~wur~ViE))) (l (q (a (a (a (a (a (a (a (m 21 jVV) xw2) (m (-22) wgW)) (m 5 wgG)) jZO) qe2) xww) (m 13 wia)))) (l (q (a zq2 (m 32 jVh)))) (l (q (a (m (-64) jVS) (v 2)))) (l (q (jVp~zYK))) (l (o (q (VST~zy6~FVP)) (q (jVR~wlm)))) (l (q (wgW~jV5))) (l (q (wjc~jV3))) (l (o (q (wfR~wpz~jVY)) (q (wfR~jVp~jVE)))) (l (q (a (a (a (a (a (a (a (a (a (jV2~xQo~quT) (m 6 wgW)) zwM) whF) (m (-6) jVK)) jlY) jik) wkw) (m (-5) wia)) jVH))) qBM (l jVsE) zMV (l (o (q (zss~jVv~qeE~wpe)) (q (VST~zy6~wlm)))) (l (o (q (xVX~qz8~jVB~whJ~zI9~whF~xWO)) (q (wf0~qdW~jVD~wgN~qc8~wgG~qpv)))) (l jVsF) qzX (l (o (q (a zq2 (m 64 jVS))) (q (a xsJ (m (-64) jVS))))) (l (o (q (qeG~wpe~jVn)) (q (jVR~wlm~jVZ)))) qRh zl5 zKs qGX (l (o (q (a (k 29) jV5)) (q (qKc~jV3)))) (l (o (q (quV~wgF)) (q (jVu~wgT)))) (l (o (q (a (k 20) jVr)) (q (qo5~jVc)))) (l VWn) (l (o (q (zCP~jVD~jVP)) (q (a (jVN~jVB) (v 3))))) (l (o xsg zrf)) (l (o (q (a (zCe~jVI~jVR~jVJ~jVp) (v 4))) (q (zAX~jVN~jVU~jVG~jVf~jVY)))) (l (o (q (a (a (a (a (a (a (a (a (k 9) wkY) wgG) jVU) jVJ) qOS) jVu) (v 4)) jVN)) (q (zr0~wh6~whF~jVR~jVG~qeb~jVz~jVY~jVI)))) (l (o (q (jVF~wfP~wur~jVA)) (q (a (zQS~wgg~wtN) (v 8))))) (l jVqr) (l (o (q (a (a (a (a (a (k 1) jVI) jVs) jVE) wkl) jVi)) (q (a (a (a (wh9~jVN~jVV) (v 5)) wi6) jVh)))) (l (o (q (qUR~wsb~wkY~jVg~jVI)) (q (jVa~wt1~wh6~jVT~jVN)))) (l (o (q (zss~jVq~whF~wjH)) (q (jVD~jVK~wgG~whZ)))) (l (o (q (a (a (zCe~jVB~jVq~wkY) (v 4)) jVI)) (q (zAX~jVD~jVK~wh6~jVY~jVN)))) (l jVsG) (l jVhG) (l (o (q (jVD~wiA)) (q (zss~wiI)))) (l (o (q (a (k 39) jVk)) (q (a (k (-40)) jVL)))) (l (o (q (a (a (a (a (a (a (zY3~jVL) (v 7)) (v 6)) jVr) wkY) jVB) wkl)) (q (a (a (a (a (a (a (a (k 13) jVk) jVF) jVQ) jVc) wh6) jVD) wi6)))) (l (o (q (a (k 6) jVH)) (q (a zeH (v 2))))) (l (o xF2 zs7)) (l (o (q (a (k 30) jVk)) (q (qXY~jVL)))))
private theorem uCoq {c:Context} (h:known c (follow VXc.get 94 false)) : False :=
 Gap74.udq (d 95 zkB (d 96 (jU 16061072 0x5ac385fce17f1c2543270870a4802a500683cd421711997ed63fa186cd46b) (jU 13898385 0x2f477fe77fe3ba294ee3bc0c80b1bd52747498ef4ccb0948dea92c63))) h (by decide +kernel)
private def wcZ:=tree85 d (rL8 [zdh,zEL,zZw,zM7,zkT,zUS,zhY,zSv,zEP] zdh).get (fun i=>[((fun t=>jU (t%268435456) (t >>> 28))),(uLD),(uHV),(uNV)].getD i ((fun t=>jU (t%268435456) (t >>> 28)))) ((fun t=>jU (t%268435456) (t >>> 28))) 7 4 2
private theorem uCor {c:Context} (h:known c (follow (follow VXc.get 94 true) 17 false)) : False :=
 Gap74.udq (wcZ 0x466059664e3b1cbd367fc59a3e8959599128118dc14930bf0cac4accac4acbc1c01c2ebd3b3e8dc148386c1c8e1c9252c299f1b20d8a24d2f391f1f2ffc3cbabcb8879816daf1191db8bdb9059876b88599059820f8fce780e79647cce7d8c14bbab9cf23c4586a546338b0e1624e663b15948aede1d9a1daede84baedd960b98b9dc7baa96ef998fc283ba1d9610fd245245e874dbbc7e12c79dd7baa3e081da185a494c8c671af67c4d0ebfc3534a2d49000e4d64444d1eb0d68d47e080129a6fe895835f412c203e87123f9514bc7ddbff862d58b102c12f697c48f50213ec263f8f823e4b9b84797c90b58f91e22a3520241c7d6871c727ff098d531883b025eb09c88389c7384ea84c7e8b011629c73397e684e81ed51623c4566a4c543c51678a9a59d1ae9673085ed09925cb7efb5747f6058aa9b39c26be84d1ec478498d49888759ca95669ad5992105f4ec6694b3becee8e9f9602cb52ce1c5ae1d9cd472c8f0801a95118e201149806430eca0824019a0bdd98e429743f9a08112da04001214902c4f56aad2a87d59dd0f300602610a62a1f2a2548112a3051b30470e4129715cf3998ac53dfcb83c9db8ff971aaed5c641303da16c9fdf21baf7c3de41b3ef9054b8f45822c260f278f71f3dc9ee01835d87fbe5e8b23882894d0d8767d717fc1a991a9b06e42f0621b831b11bec0423968ff4740146fa6b08f0921a98108e36ee6acff15649c29559216242e485c901b3d0a9a141cfa82c46cc48189406ddf17202e40b959c2a0b9319ec6251e22b352e321f02c97a6cff8b347d12b2b32250231b8292617e295995895978380385d7a767d1b829070d8391c3924a54503e2454e652223a58a5a475d247296b864583332e4b43a5e5fa21e9dcb22e6b82d0e1c3e3b2878e93ce0ffe0ad4ac42c7e7e71e33e38e13e49e2c6a1e2a40a481e3f013fd48239f891a078f9027a1c4106a605938ef46b30937ff23ea1aa3e4a23f7526024d15ae9ae8d64e0200217848debc7e1a377526e1b6d035a1862494b8b07c6c8349163849cc8f3e5ff1e58794e2f2c87905b46f8893b65ed96d620f883e3c5883e82c841e7723c6e4f8994e00988f8891a4f049d0c4164a646a39353118f7ffc77e826826a5df91000ad8dec2271cbf52d947430f747430f7503b07b8ee230dcd71326a8268dec2234d609aa1882c94d0d870422356bb95fcdca5fb8b72881202aa265e063078349b87b30f621ecbc3d904c673846ad8878b889169487a08789fee1b0694687a10f490f021e46e224c49848707e3c50f27371ff1719576571882603d90b6be1ba83660a9760f003c80f278f7a383035dbf83ccef7a0828d098a67f26dc7f805c7015dc05c6923d56abdc6e371ba6c367720a5e78804260f271a4089d7349a0820577f88cc089d30f3121b180e47) h (by decide +kernel)
private def whl:=tree85 d (rL8 [qkg,zhY,zJy,zMk,zUS,zE8,qtS,zkB,zXM,zQU,zyU,zT3,qbO,zXp,qpq,qgw,zO2,zYP,zMO,zJH,zV2,zMJ,zEP,qpL,qm7,qoY,qd7,zWC,zHj,zZw,qng,zGA,zJC,zGg,zWM,zHp,zSv,zdh] qkg).get (rL8 [((fun t=>jU (t%268435456) (t >>> 28))),(uK4),(uI),(uAA),(uEb),(uRt),(uBs),(uXr),(uAp),(uWY),(uNV),(s 6 13 9),(uAc),(uBe),(uA0),(s 7 14 3),(uQ3),(uUH),(uLA),(uHH),(uRh),(uFd),(uJQ),(uGi),(uNX),(uW0),(uLJ),(uHM),(uO2),(uRr),(uBC),(uXR),(uQ9),(uIP),(uJ2),(uIt),(ua1),(uGS),(uXm),(uKc),(uG),(uX6),(uXQ),(uTh),(uRM),(uD4),(uav),(uKZ),(uWw),(uRN),(uFt),(uBY),(uGP),(uLT),(uQ5),(uDV),(uTT),(uHZ),(uBB),(uLY),(uUc),(uXl),(uIO),(uO6),(uXk),(s 5 12 16),(uQo),(uGO),(uat),(uTm),(s 6 8 11),(uJP),(uB5),(uMs),(uA2),(uGQ),(uBM),(uFm),(uPc),(uKA),(uM4)] ((fun t=>jU (t%268435456) (t >>> 28)))).get ((fun t=>jU (t%268435456) (t >>> 28))) 8 6 7
private theorem uCos {c:Context} (h:known c (follow (follow VXc.get 94 true) 17 true)) : False :=
 Gap74.udq (d 96 (d 89 (d 101 qkg (d 97 zhY (d 71 (d 70 (jU 17111701 0x460c3f0c1c675fe15c327c55c246c4200014d5e417c2bf0afc6bf257d7d227e0e6737c9eaf11bebf) (d 7 (whl 0x3c9c6604868cfa030cf3757fc50592c99505913d9095916590239d99a599837fa82b776596059680c33f02d0a19996592c9a165ab96589659f9be81bea0df08930d0d8f603a71981314305c6bf852a8928006288104c14028dc3e27dcce66aa997e14535281c80eaccca7f1284505284984144a881a36c96c10aa0c258b00b092102b38e60c508a885ea2c22c7eaa06085421c834342e00e0b) (d 4 (d 78 (jU 18193048 0x3e627187f18c0a5b1630102c051085f10d5202e835486a8fc17174f07cc643101aa6354c6a8cb641aaa735626ac28380d53) (d 102 (uK4 0xba8bf80c10850fc1003f13d4013486d47fc70813) (jU 13867668 0x93ed71b7fc5b22e56c9d8234049e534049d49505bd3eba0514809024b1773854))) (d 51 (d 78 (jU 14916248 0x54e647f802468c901234c48692f0426ac6ea5d08ca0c0cfed882a7910cb22f1328bc50abe212d1) (d 102 zMk zUS)) (d 102 (d 60 (uI 0xa8405e5d) (d 22 (d 103 (uAA 0x804d3a3f262035) (d 92 (d 34 (jU 8493723 0x1fdc2ff0468b1241a95268c0af1fa1c881330088a81f544885e3d121) (uEb 0x2bd7997fc18b8b9511a79abbb39b0a99ba78b84908f50a0b9315e995917fb0a7ab9)) (whl 0x22341a4d46c3a028f46d371386e4558612fcfde6307fc20ccfc2836258fec81e1b735d8fec17629f3fbcd45e0ac1ac99f80fcbfb60dbf6e1c935302e80ebe7f0eff80bf7c146d9fc83ff910b0b31003f8f2565e9e0ecf452be12204f6c6d64c0befd0d052808590d0e8a6039e8edf2f865c272c7f92e3f2621ff00c0b8173064f2645cec96d258024ca8fc98934788a0dd81712e38c7ebd1ef0b288b65b8beb617046fcd1fc17f00285304f854eaa1442a7e3e6263118c28d1462ac5e3f2082578b9fa2a2fcf9a34faff0550b9c1510a7e7ca3bbab01882e67780b991869c0290a4c248e7cc47d8c6b817153a0b053b81b8be733d1c8eabff25f3f14de53067c25e7d8ce23cfe91e46b6c6b6c791e410651d9856b6c7ced54ed4b7d0df3d3a60c0d44a60c319c98fc878ca8beb6c9f4cbd984b3549adbfb1a8a1f9206391069220250071fe6217587b89f8817e4411089880c8ee289848227141c75fbbc890673588c55c647beef0ef8341389f2bf1d82f27efecfc9c3f910b0b31014792b3d2d171e4f31230604f40c9e589ac997cfd2d3f511309737e786cd1437fae3f2106e01f81448e9524801206c85406ca36793e1a1434d37b40819a1d12407753b1383ce4552da08efe4477d1c07fb018f3c79e632301879c5ca32232f1de035bc7854ba232e054badf97bce9e71bb3c5044282c7c6404a1e78988cb9b1adfb61ea253c4100ef079391ecfe37fb04e82d972b4bb03ff22a21e64666a569602464f0869950047d1f6770869c81f90a21a9a12c0718cf68d45a9d48195cca5940605c80a5f0244071df80fd18a9428638dfe0cea3ca10511188f7c3fa75ff4056d8494ae35a1d6bbf26101ae06b9984005aeb2e4e0401544680788b504d402aa2f8d615f08d63faf86be535d6041154fc53ad8af5f0fc4546a747b01cf5f4fc7f5fe04951fcc4617c417f2216168a7f2764a8a0ebede42d0211db1b3950bfbf9f88043bc57f984b02f550425f5e0db8d78aaf8a95531042942583e2890580489891998081c9890918425b0b40b09640ae86dce7ca12c048cef0964084bd42588930d4d90003bfbff6b409efe636f182ff230b85cc60b3f99dc8281050a4eac19d0d083b1f2dc6e9e17fb867416504428a68785701c80000a6035c0b1fc60110eb6d2061ec746a10151dde872400501b0040de9e145488827b7fd70fc8281f801191d9592a002a04e5c0272a6c6c9f47ea6adf84a212434382580e42502f84414530070ce6a200c0c17ea8269f0efc70503f01f920f0be3a6243274fb9f9223f4e257f029450821f8f246764ac92c4303f6e29d2020836e970c79c747c02922258aeda6e2f828e071393c4b3fce33f3c2fe4508c23314054774a33a4a92515cb1240b03d2c0bc9c4b42312d5d347dfbc6f3b105213ca497794617cf73da3fc632e5c71834662dc7c8bb158013586916349e1e15c491d73e2397ea4310d7c2420a287c5601dc0e27239af878acde7f1fbc2fe4a047047650291fa447653453221b93d6290583d281722291cad7a21147c7d105111cb4a4948474657869c32b1c1ff2618fcad123ff023a88e40a983a469916675296f24a900d25f1144ad46e117237b53071face8f6e103d46a646701c29261a636ff2ee7e8a29ff0260ee0ee6269ec64ee628b5f65442488e76222307608a9e41884788be0ee6b675a7deae3a03abe483287e218231aff25cfc688ff80605c0b9834f2645cf694b26c2411c58e901603523030210a5cd59b535eae140f81948c8167343e3180e3237c4411f9c37f0208844c44f7018627780fc62e4581818314184462ae323c7ac8c22186e2a4c7dd11aff82b1db19812b1011fe097993da3d81eae98fd84745184185a6005ba36d098eb045cc479f1ec24c222d05e5f))) (whl 0xce6811170d47a2f9fc827ffffc7ffb7e2f7e0fccc81c1704768d03b371d009fdbf176e0762fd0716e0a0261c4389c11dcbe1dd5f9db725021c825363180e3a6ffeffbeff0216165a029f256664642781e04cc0332472849666722a2332224df28219ae57f6c1ff6e48ff0458b1e2015c72ad293504cd54ac283c7d0c3818590febc8f0ce837cd522f214424402980f985bf1dff0b198cc7969fb248a50e4c701977c126c3448cc2c43019358ac1a19916ebf63c5ba3925b868322b19ee7131f6f44d7fc2b3b63cac809fc15e69ec9bd83d2fa67d84e8a982c21849cc1981f436c931d7c11e4c75edfb0a6122f18e2a83f1feb5235ff85731f0083c2b90090599791d91ea1e80f22f8768fc742fc2a4c440f90804440359fc8bc4cc5dd1e7c83017e11))) (whl 0xd26a3b170444e288b0f0f4682f9d4fe38974cb1f4d2b3767d887b2d121d8763c48f28d8a76a7939e13b39298a9294818978926497642c75d88f093d057f3925de10d3921f1a807f7fa7feaf43f905fd05f87c790712e008e9683b3b8ae6743067c7b3384e4b80e1387f70847583bdddf2389f1161372f383c1ffee19ffd2f49e020dfac2a842f24801084080a2d107858966714a4d443910d2f1d155bdfd7f7fbeff8180c0642d81b045e6f3b95c86072c0b160231961ad388336aa446331162bc08574f1149270a4fbf9ed31acfe158aac10d01255b274336c9365849f8df2849f3670093e1a68fd3c8a48127c2d93030893f210be3c9c24eafd24988724d0e8e003acff7e1fe10aa122e6145e9a338e51c821897c4f002812f364025e409ac3589f645ea897c873c8169612d562061cd0e0be03b81b8f45f3c1d4d0733ef8f293e0ff24abe44e7f179f83220ffa41c62f18bc790703fcfd271f8bc7e3f58fcc1f3cfd3a1b0416d43620c9b51099093c5e4fba7317f38054014905b8a4fd690872c91091803b91fd1ff8ec578cf356635bc882bfc8705e0bcc382b3f4e6bc8ba1703e24cd5b7f222cc05eaaf15e9f7ddff94f2442187343c3000e888f4e9b5326823f77402fa008a32904c1347804a54fa0d01e8f48f1fc5139344c4c26262b47904a591e1a28e2644d21e925323300e722a307f9f665fa7f7b4f68f405f79c7a1f4047abe9ddf53ec4580e235241c00e47b0edfbfb6ee17e88444478808fb87c47d151085d5d9389b8b4b6e113126832aa8fdd96ea625a3e3a37e786cd39fdf3f8083700fc023478b115481b3c03651a00513e0a3434d37a320103343a2400eaa14680bfd84dfc67ea0bfe0508c233151dd38ced2b4870bd3d10334a20a23e63224a23204c83847d746c2368cd4dfa5348b88b8a90d2fbe51fefd0ff0a115d9a848badb11368934b2a595265029527ea4939f9a0119470105d9944a961b13f9fab9248318aa588724d0e0d403910aebe5ff7f3fc190ba174cca788193c2f89f93f23e05504ae93312b17485a1f38c174c592b01032b944aeb932c64ac45e43c9fefdfe0a221b2a7f440220efa825a6493984cfc49021b49f460a96f994c43d41d38a244683d058b85f3f84ffc1ff8fb1fc82bf910b0b31002b4792b2f4f075965292c25350c1c060b107fb260ce40dd9d55442c86a7c5701debff06f67ee80a7fe73b5cec14f17c082524f826812bc00d24f913e04f9433353f7420187e03080c60d9a7c334128a00dadc3d46a686b01c746befff9864effe0f10c430f1e461c472343541c4c380e2eac112722218343e689a088433ac8321cc70fd61e452c5b3fd70dc5f3f93ff02fd8539fd5663f982ff9185c2e630b8fce0b2b99c8e942bfc668f00694f5b8dcc18cac4220bf2e10ec2ca6a785d01cf4757ec773f6adc7f317fc0c2e173191e6773391c4a4e2b8fe6334485892890b8dcc63a2fcb8c6c4b3ddb2fc1fb423e4c60fe100a11421e40467e1908888f231f40ca889c98d0a1b28a5bc4cc45087b014d2c81e23fae1a05c3bd70143c0b1352527ffb7e7a9e9fc103a1d2126088f85e8d8ac2040ee0278020673800ce40723fa5c3a761c2781b21959130428a68805d01c583fffcff7cff0281f813f105353d2d235240ace0056484854048048496454d46cc9a80210a8a60012434422a80e6fff8fef8fe01037007e00464745446a49a321a246800449f024642a64cc1002888124343a2500efcc29dff83884423c746188c8c5a3e09744469e310a04063c11e188478243319f8db82832249ce2a27fbf7f828886ca8fd200882528909afc12a934a24d2624810da47a7054aba5522211be328a59)))))) (jU 17111700 0x11830fc30719d7f8570c9f157091b1080005357905f0afcabf257d7d227e0e6737c9eaf11bebf)))) (whl 0x331948e1c2738daff0f87fe2f847624000a6fc6be3fe5fe4fea09953f9d8fc0fc1fcdefcd70e41a94128074627045901e4f4e367cfc4c77e7fc40fac0f91c9904d9367904489408b67a367836789b398114fb66406644f1367cc9670d556641cc916646f1361a181b80704038ccd26a341c0dc222e058f45f3a8f0fe1927c277e13675e7e9c1b2721c1782f30e1ad1d392f27e8fc0fb3b524e508959b50843080602f109dea73085c82af9daab510d39a1f1ac071c25738e84ce97f18839a96a82f540388c004c730a48c589360bf46521317c7f28cbf118a0bc85e4ca401790bcfa9271645205fd38e88742617930f5121f1f00713d2d924825403147227e2bff2c6ff1bba00bf9142308cc5002efba719aabe955f4548c85d5832e97625608586d96ea3b1ec631089dbaa0ef9053fac6e96378560c0d301a11e4071d117e71a6883fdff870b0b445c39f28d8fe8fdada39131a684d069b22e2d15582e2e2b2fb1f721dcf93768f500a2922017c077a2f9d4ec7f13fe982f9f33f96e90afe842c2c78454fa47ad149941c915e524ba844a4bacacf94ddde54d1c859490e8a60396bf4f7a9fa05df2089a089161033852740152620e23b9416ac2014ea9fa20a95d0ea04426f388614d4c8a803e8e6bff87fd1193fbee101f92003050c14c8001c07f421e0a6cb132c23b15fe4746471104641f746300a0f4c22e0a2689a212d821305e5d4e520388ec9fdd19fe6559049a53f207c400502980347e4329b2ca659464f9d97c910cbc347b3256902894c8ab4f6554cab0cbe0594d0f0c4038ecef9e1465738bfbe4fe0401405213b021f86081a279164482a681467100a3299b005930a29c42819c319a6dec20598d0f8c203b64a5f69dff871b1b1e74e13d4a897a7a397e9b2ae8d84218f38414000d9f09eff4bb535194051490f0a40389cce5c24e77ff0f212679e8e713928843b369977d9ba9d1e9874ba310126bce676e9a4d3859890c8a003aaae0882c0a1e1e8be7f20bffff7bf01ffe6fd6fc0fc5ec0f522432444429c8e888a6009fd1e9c2fc8a45100d4d100a44a417da24724c14fc7a211a88720d4e8d2038ea6951fcaccfcce2dbfc1b54da21d64f9d9d1c9e824fc3e4c9804c0093e71e0127c19d0ee611fe41d2a229f5127e79e44c1261c9c24ea7724988724d0f8ee0390851e8da5f3f8fff017e7843a9a2cfd208fe420b05984228e92593d0a071218dae49531253a0b15a7dd5c10c021abadc42ca687c5b01c53ffdca814fcbe57c050539891701344902833046047ac5279537b8670334e8adc30e6a544901c757fcf16f4dd2f9fcf17ff03c2f85f31e8f3cef98d31a08086908dbf1e33d0f1cc410717c6f9cf13662ff5ed85b53c4b442ce687c6701d24844fe221cdfe0508866544c090802208cc9304ca298252964c0219a4330a4e94bc24a8a584701c887e61277fe0e2110878e46188c8c5a218986031754464f1884bc310878243318fc69614625302580e27f4434f7f852218f291cc2480d8244c4e6262e29b320f9090600863d26652d6125252e2380e2a328a28c3f398267e69bff124d649933b205e4fcd077898d431a0b004fc982d67ac1863b104cfe1ea4264fe98dfec191ea263a222b34303480ea21f998267cd37fc492b24933a40b93f283b9f9f827e18272f5824099f8ac018c67e3fa62ff8e80b62ac14aa220a342e3000e5c0dcc1654cabf802255484044a90488086c06946d06c06c434c12cd3c16565a11cdc6918695f6881e8352c2b80e7061e0844b133f913103651312c940d13b840c08a02ee04ddc0770870206295382112fc1b09d7a133ecbe22b25282e00eba02b255)) (d 15 (d 60 (whl 0x331a09c6146329900e6919810d4223b170e25f3d1ccfe7ff08fb74842d78d1dbf9142308cc5034fce03923184a115c68211e9d4549d518d531c2318d4e6757d52749510a31a20180075ff6ee472fcc2c010981a40589140c143046157f0d036d70921a930d8077993a335731f9187f22060662023f92345252a1727f991b21b1443031363f916a9110d9f277d1c9de1d881bf8dff0a509dc2901a6ed2c8852e2314a292231c73f766c4dd09329c67b22ed0eec9d109d90b39a9b17c071d7a1f16fe28240815825e00205185034038512fbf97eff998fce27fc0c0603212e06c117abc421a08690072fb04f27009e4e703524c06774bcc26a1856445765c487f62fafddbfcf63448bfc08a8243e04560a450953ec72f2cbc912005c9f7007d4243ce0a0121e58d3608d224fbb44d9329d9e430a8c05f478903d468787c01c4bf3f27b7f060f87ccc47b02c485a131184e81ac65969f458ad141f390d8569758fc4463d70d674238fe280180581d8f41822c201601de8be783d9fc9fee401790678eafc80282980511d1141d1c0d2c10513c9148a554555190bfebe22130e8ff696f91f9d2e81033022443425243212200b2623f89bced11d3453e165352a2000efe80530c7fd990077c8710a7eddb7f2241d83b3121b48ec51d81d43a038a98f7262a08596290801475295d8bb3053cb160e7f08658cabf9387fd900ef7c8f05f4fc80702980211d1146cac94ec907e8ae3f20e1e546e4f880bb95fffe57e605800a14c0946825120941388e1152909c4b1f966f699a1958b4f8598d4b08c03afcd454f7cfe4a71dfe46170b98c027f35b8f4ba441a097d4d4a66694034b025c6e67b6149bf9f589e4f8e852ff45abf63f417f810b0b22f8123cad89918920bc5a8ecc80eca1a01909e205aca1f839510495bd07e9e9efff3d511ff0180601908380d8113d4f1a4a9230df6087348043954d401c9450cdf13cc967842155102cc687c5f01c28499f7fcad3c7f8082c1661474aac6e57231dc1e26328a40a0647204e00b3b8a51cc7e2012b8a62272ce5b9fdfcad3c7f8082c1661474aac7a5d249dc1e26328b00a0648a10e00b3e8a51cc7e2012c4ac2272ce6d5e210fcc53cbf810c4c48ee588b89c86108e0e2e570b916162123d203c4773fbc502232be3cbf8fdbe4f4fe1417c5f0f2846a03f239502611821d032286492fbe8780e0f95e26805f0f705817ed629aaeb1f9be4f53f82837cca11f000711c5405a13412a8143134ee04418854c017cec0e010eaf028258ae329c7c6353ef7f05e52f081105a33d5a78cf4a7ac29f8330c24410008484a26cc2293d69e94e16122081042bab402262ea9e36bf015de7d4ff0a9554882509e2117e84afd17412be17a3df13f01f846e1771efa3cfd3eec117d6d57be27e13f1f8dd57621c934363580e8a6d47b011cebeeff93f2f3f23105e2e08e71f1768ded5ec978c7103b5cbd25f05f20bff2f5bdcdfaf497c97cf82ffaf7f21e924363400fd91407eb07f858ab044b5e2305786f15e41e20bd81ebf7cdf9ce1a735221d80e7d4b2c52d948c04ab8d8aa5e0f1954a867eafd8cebe5cedae0c035281c00f0d1fca9d7fe35d07535c8c46c2e32a4e077801675e75e35e4161faf1c72fca9985c8744c2e72ad61c9252e2b00e2b5080bcba0402e45) (d 92 (whl 0x194446867817f00080630981014d2a808c80068d7838d148052038ab4190ce4e14a5c2e1e997ff839a43c7239d0466139d26453399cad3248f92490a8a44e725b7861894c092038b0fc7e827cfccbff879fc79e9c27d3c5ead34982c788041f39cc9a7cd268847e4f273809f3c2fd31088fc2cc48745a01f22081e3a85ff81439195070542400c1038c231b55563c193d4675bc28a8a543e01d3c1dfd363f8fc66ffe1333d077c269f19269da33e9d80e3c701c3fb9c6cc189e6df8c68c711cfc30e48685501ddc8a7546271cc695c23f197fe0e610f1c8e7431691e1d1383c86553399c6491f2492091089ceee14625302400e4b5671f11d7fc193878c8e68e2670513074f2f133311d207a020449090101c4e6ee21b5e08711a4fb9e31bff05c7499723f7224358fba9d35e57c664c8eec34a8b3df9340b39a9310c07592ea389d89514530f0263ff00916541024e243c59b22489201472490e479d812008c004e458ba9225ac34e4a685401e76254514c3c098ffc02459504093890f166c8051c9201472490e479d812008c004e458ba9225ac34e4a685501db455a0b246272b691f909a47d7414f28f910f29e0db248998523e54f08f95a1e13a50282dba6a7a36f5c4769d94df532393d532343a43232c8c8a9602dd912640db84c8cb230c8e5e7abb8e9d6475c2c06a484a01d38d2ca2a2b) (d 89 (d 111 (uI 0xb2586240) (d 97 zhY (d 104 zE8 (d 78 (whl 0x6923b9f5793f890d31909f308b2344413e813ea750639e87fd19d327e40e0a67d27c30c6a504601da88c220b010f45f3f87ffc1bfc7c63f0413fe4708c2331c2723ce2283a47a1e03ab65704521fa429024118837ece609727a9c537bffffff1ffe6fd6fc0fc6640711b82b84680ec94114017d07401909bf63b0bf20e10e40e00e10e1fb70d712f83b95f9dc3906279c760515f908673ea3f854066c3366a850694480f25e1289244822495700cce66025502a9855f13022209a94882441cd9a2862427930f0ea6025512aab9a9039268887f01dcc6604051e8d678401b8da072f9fc37fe05f9ba7d2aeeffe46170b98c3e8f32ba3bc5eb34894d5e0013a142e3759982fa9afc5602165343a2980efa3b5fdf1c1029f31a7d7f82a15c2b9951027f4cb792b34e254549db1c69f0b1a313628a82b8d74f1bf58d7c7046316282ea1f7f7c5b03bcba7bfe06170b98d1e677312d1c902e2b8cd463334c058b0890b8dce63d317d4ddf08273be33a91337f959f448832c880c22612f841620e245201500e3aaf777912c9eff010f02cc24720109672291191e291fa4de40f0f8c8243b9613e213af7afe2170fc51180ec21127f0c61c00e1461c1200e6cfe3087f31a797f814633151dd38ccb22c56134e117541175003011f4845d508f4ebb80816634342800ef2e07a369e00e752f9fca4f823e6324c714fb539142308cc50648ee946609022b8b0aea464ea8402092b18c6ae9847a74bf1abc22a39e34fde9f41abce30e41457414561b11e84c8316440212e5c7053ce4f293c85e4c84ee502140576444212e9910a7d1e501282220a35303580e3a2f2a55f9e59771fc00282980523a129d5aab74a38930145a7ca229e2b96b1c5154fb2447afc57f14f82938efa7db03562e7fba9ff7cf7fc27b0fa61f4c793d9b065573e462c4558f8194277390302e7ab1347bec684dc009be997d32ea67c455f7f7d8efb22ce70cacb1a293d220c243c4500e5f3a82b5715a7bfc085859891e4ecfcbc5c6965446550ed2c6ce4c445ea52e202037e5fcc33ddfef1fe042c2c7851a47ac786fbaac589e525c3da927e0c442eb2b3d29392537494791927e2614524402d00eb7a78677bf4f711fc0028290b6008e86a7c5c488ea19908c0665ce0e154f850c86d1f0823b6e4305fcb5a7a0ff082a82222cbe7ae72e52e43692a3de22c02c4b63de9266b69768082cafa835f5de22c22caf2681c834363000ec97f2102f3e53fc252a9488428338e8e6101e8a7429c1f7569478714101042adc78747add3474c947475101f5c38a0828237ab621ea34363780e08333b01cf05f380649e3389f928fe90c30f208f89cc4eaa855e46410a4928f4455a27036b218b61741c64a744901c2993e8ea220a48ee1c997f86a122082361c1080e423ab40b87f150fa24586566c1030a94a93fc80e246201480e9e477ffa7cc6653310086e009fa67347a7c6710883fb94c96216536241c80e6a2df1ebfe5f9fdf15ff82ea5cc7a5722e05d3d78db2366680d1472be7f1d2ba571aeabd0d09a6f46218734342b80e2b3c792fe51e7ff1141fe082a416088c948d685122893bc6b240932701397e27e9d492a49464aae4e1272ba7413a61c934343200f3fb08f926ff0530878a46982480602989a61317a4ac9334c421e494c92d6126252a2180f77e8e2cb6fe1b19916c4c4c11444221cc398f3272a1333c07fc0ce95571c424a7c13e2291e3391fe37d1f9ea723fe32343a532322a43c0587d91191c19036e18e7a9d8e91bb22d620b25202500e4f) (whl 0x194cc61163b9a4d4452d7f215df63954ff1526b235221289e2117d84af8be0117d022f25e4095c468d98a5025184af166ce090c2aa5a8045fc257d598a50a53f8720d0f0ea038208876ee14e477e7e57fe17011f023e6b15d1c3bd88fc5c03bd5e25906b8167258840118d782d2f4bc7b0bc447e0efe23f45884212bde816634443880fdf69a44617c27c0ef183fe08319a453f120c8f4990ac0ef806470d852641d8a1a68391ddf13bcc7741dc9df19a5059feefd1e3b91de21ca353a3980e7efdff0ce0b26ad1c2f0cc1300bde240a7406db3801427acf8912ae1186612334342180e328adb1888f9fbff83cdc13c853146b38d6b255591947f299dc071439f047a953e16635282180ed213))))) (d 70 (jU 14979730 0x27cd27f14889a23854843805e36ff2462c651c31c11c1f1615a7cec9a36ff6b) (d 102 zEP (d 78 (d 69 (d 34 (whl 0x680219093739f62ffe0f10936791d30ec4a1f87e48926f95fb32413324e700933fed5e49262166352e2580ee2308ff337fe173843cb91bb0ec963292f1acaf4bc353be61ecc8dd8c22eecbb576626167252c2580e2a07) (d 119 zWC (d 104 zE8 (d 100 (whl 0x40b1a55bc7f1137abfe06170b98d1e6773080c4226208c404321611c048a284425d7643217d05dd0825bbe6e7f81d36f9f1cbff0cb822e08b9b2e2090188bf60ee608d89be46980506934c8f602bc845322d48b1e7c8e11222ea1e4f7e11084441ea35383900e5239fb19a808f03fe1c0c075c075cdc0c459d82197494e1b3220ea3fbe0a023fbe441422ae20ea4f0eb1501303a403a38a301d750c3ee86ccf1e074822c35383f80ede7dceb8dff82e1bc3799747ee43c6181b110703ee441d0838be46d0300636e35cc51e39f0dea2cf5c30865714782e3ee07) (d 4 (jU 14981781 0x12535c99786fff85faafc460c5c07288904226abf87706fe57f08e1dcbc6131d1d724772abc263c) (d 99 (whl 0x3381cd2333511d0a2c7a2f9fc4ffc1ff8fb49357f2216166200567f2764a8a0e3f94f292c2f3f0c1c060b107f4f067206e24bfebe2164353e2c00effffbdba1e3ffedfc5efe0fe66607226dd15d2350772337098ec027fb7f1b3b8bfa0e937050879b80748749eba97e1deafe766e4a121e9253c3900e3a7fffc7f27a5a448cff0484e1397e04b02369e669926262661bb1a233c9269240939a2a988cfee692482945ed8743c1cc147a3717cfe9ff02fe94a5b4935fe442c2cc42cfe4eccc8c5c516528a56810fec6d3c17a9470100a5510a21a1f13c075ffbf465f98580214143a031107342412591a1fd1be88e67e549f0d6271d5feea356e9347fc0c2e1731a3ccee71288bc5c6d19a24a6a2349a42e374f17d4d7d2a9111e1fbfd16dfb492417f810b0b22f814793b3323125b51d9901d943403213c40b5f17d7e0e5441221770389b8f45f3fa7fc0be4525256524d7f910b0b310b3f93b33231714594b295a043fb1b4f05ea57ed58428868784d01e1ffbfe102043f392e4080c085078138a805982a502a5165f48c149cfc33ce6b97e90a45254844c81c75b6f3dec22035b2203647fd7a4ba38ff06286db062c3a37a76665e45e28ca4ea35b435b2ba61022222154f111f8b3e3c2103106a706901cc48c2708ecbc3860808543c3200240c28c3c2201c85d4be69c93f8ba7e570ce90d4b90878fe478a8f101baa10461a918b337686ec62b0f4f13eee9f2131cc365c70920f774873121310d59b191a8071dc280185c04e0c40c13c14228877863c03a24847eb0723c40be0fbb0517f1a1f8a2301d81088964fc4070a30e0900719d3e0fe57a25427f812a25828a534671ca391040e26546899440848d9a413f8e465dd013310c39a1914807733c17cfe0a15ff824ef847c799b3f9185c2e630c9fccee6522898fda6b006b2b06a203e504405d5f000be9a7e5029035a420594d100c0039bfda16ee136323bff189658e279f23da287b0ea0411a8c491e2c976a82102f2b1e410a104a44851050e8a803d3fe5df23f0653f3f2fc0a0ce648f0009b290507c1703f94551faa8783e679f04704db051a54ee7a0a1038ebb0286e3d90c3c38bff233e128ffc0e1785e63a3ce77989f427cb83fab66b8022b836812609799e7e2fd367e58164097c82ebff2223a16f3047f221c0a3fe06170b98d1e677310d0865e3f569ac1e2b06b08a697309f8be9a7e50293c847812534422e80e59cbefe545ce92408570bc00611d554f1600e235221500e5a3228fa9f94927f8492a9248ce901723f281dcfc7e2ce5199e831c0918ccf42b0070cc7e378511262733d7c63915824aa220b34303300e9f89027b72517f8109093123b8084800c0fcd4d9cd514048d2465452eeaa21eb7e28e6fd4cdfe19a0510289b3496240127ea16cc0a67b1011fb46ee87d2bba1ec17067b42889451cfe7775f3e91ec9ee21c934383300e344fc7bff48e4d07fc50626344f14190be8a090125ff823645aad1267e84e667ea37009cad124e1a2751c87b44136886646ca894f6882620b25363a80e45) (whl 0x39a4666a0b1e8be7f0bff264ff1e646dfe8c4c4c3c6364732111432898d15389c4c3d61c5c1426427cbcc3c1ddb82978d1d4c859494f8b603c68ec0b81b88e857a2f9fce6dff823fbd4755f4787f228461198a10a3ba5199a468ae2f2ba8093aa8182918c6ae882211e9d5f054110b31a1e168072ffcf6087011b78230dfc8818198868fe48cd51460410a7d982360101a3ca626726287b2040a21a9d144077d1d4bfa784bcaf383fa7b1127f812825f025828a534673ca79142b84bcd900979626900393427c114a65c63a3d218f01723f550a23a15e9006e2f9fc3bfe02fcf07b20a3568effe420b059843e8e92593d1e073f4a2892af29a4c162b549dc927fe0f129542165343e2d00f4ffff29f97caf80a0a73122e0268920506608c08f58a2547e54dee19c0cd3a24553e2211e3b1f039acc9890ae808a85020b46f12f2423251e8354e02d66493f8491524233880b23f103b29c8a7222e8354599d0386c073b999d1e546ddbc281260e675f0e1b4f2973a21ea34343600e257f80676e6c13482979f5fe3d420c20cfd44b87e135404af134210e50b90b9058131101a09960a08852f8166589063f09ab2e58a162363cfcf01771ffc1e058166791aaa8026400435956450724113281f64506520480c002cfc121cd95f0fb5017c2166343e2e00e2d))))))) (whl 0x194d06902088d4163d17cfe1ffe4c6ff1e31f0427fd1c46230f1c4e4739143a7659582522383c3c709148242320df2f387825d3cfc74790c3129d178078d1d81333d1d80e75371e0be733f9bfc0bca4e99523bfe4050a603a3c2a8ec5ac445158012b46ac305d45f4a4424668744401df67becd918afc5788abd863f309a2bdf957827b09ecd5e052140811b22ab1449c927223ce485fa79b2366135f06263848f97b3d8cf6c736469115a20a243946a748001c744af44b68b3df392e2937cc8c7fc2312a254791a3b34401d07eeadd4281655bb0f321e406e129939532a7cf0f4bb7643114c6331ef99380ab729c7a645d3ffc00c05c05cc0d1c4cc5ce64a6490802544d44c44d1490f8cec05c45c63cfcbc84ddde8a44435068786601cf39783fb38c7f117f8080c0661008fd243433a33aa012dc5a27136278d0e0623441cfc4a928ae44e99fbffdbf3d4f4fe081d0e9911f07d3b15840a13ce10058491952e1d1e8d870a1dd617f21819130428a68785401de1004742b717cfedffc07f97c416eff9777bf9141f07cc50f51dd1041d245110209643d4d13d060e8a657c5f3b45d3ec8f7f054b0c31a1f1800747fff23f742fa0833041388d128411a05c16588fc4dce3713a4911514f0b29295104071d19dccc4bdeecdfe4cf1ec8c04545426785e64808422e8335f5f1071a2930ec07892f9d12bef15cf7f810b0b314793b3f2f221a49517994a01ab04b1b31fb1117a97f20a1011cd70a3c96fffdfcf711fc0028290b6011d0d4f8b8911d43321180ccb9c1c2a9f0a190dabe062c20490d0e89c03b25fc840bcf94ff094aa52210a0ce3a398407c768d5a51e1c4da0368ab71e1d053398d3474c947475101f5c389b426d2b8a64ad887a8d0d8de038ccfc0867e91bfc144436523cc12201104fd2b52ba4d213349cc043b3148254e92988852f8a9fabc9ff849d52723f0805344cc1d33854703be465e1fcbc89523d1302a44e13978ee95207a8d498a203a28ab21d8087c3a30f48d4481b3e713d65920992ae7b51387f83e84ba6b10c6570747386ce24af8f63a99c616199c50f608ccbb7487e8966aec7338cce281da6e8aec847b1d236ad1e5628b09b3f497643239c472860094d0da03bd8455ecb204cb5948c3ad4a643c38aa0d955e06547d2d79501ca6a443601d1d1f5ec70ff6f74c77f8b1caedf83dcc63f73f97e5f8be77998060b3dbdd9d7e8ef747304c1fb3ee622849f5baf36629fe3674d990e794faf1a9e54fc53e14f929ed05971122048991e9d1c8e82dfdc44891227f23d39247214435363080e27787d845dfb61bb0a5cd6cba1ee945480ba5d371e4a5e13f786741b37d33fba8776f0bfc76477227c8eea43)) zSv)))))) (whl 0x682c9989c616522acefb8eff85feabfc8259053369e243444a9f6f576ea62c627044e4316ce044ee7b4f125a862c62708113b3139bc49668586201e149a1c5b1dda7fc2c3f5587e2107c06819015b2901e44c6452989c80f5480e7e9b10136229c5b5f9b127f203cc2bcb26c419b1229b11bc55e68587501d146c4908ee490a9021a018d1e24a2ee654a2ae24024aef64800d11f024248225a1fd0fb1484ee5216408d018aa8328a51ee6a94ab92024bded2006654396090a4125a1fcfeb2c2773111d1bb14bae170a9bff97aa55e4d3fc9288395047c08fa32ebab555c623549be51ae6f7e18624302600e8a4e32aa31cc31ff88eb1c48347084270415d6a42392312865cc10025ccbf35a3942474c33441378973bdddd54fee8c1ff9072f0723c36531ba2782098a94cb4514c14c9a0fa60260bee882d182c494f94cee91a60cc4a61b87a490d8c803a719851f90f338620b38c5ff88bac5d946210be82620f0ee5e010beafe29769401880c4b6757a00b83d26c56312f9884c4fe1e934343300e2a1cbf6b0195fe0a6712908048b440dc6e0b1b81456a21f88be50eb0ee9e2158dcfe224df777553fba307fe41cbc1c8f0dc943a09e08262a532d14530532683e980982fba20b460b1253f252e846983312986e1e924363200f2ada0a2a1f))) h (by decide +kernel)
theorem uCkm {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44:ℤ}
 (r0:weu x28 x12)
 (r1:wdV x28 x12)
 (r2:0<=x30)
 (r3:wpb x30 x28 x40)
 (r4:wk6 x30 x28 x40)
 (r5:wdf x31 x12)
 (r6:wuj x31 x40 x28)
 (r7:wqZ x31 x12 x40 x28)
 (r8:0<=x33)
 (r9:wiO x33 x40 x12 x10)
 (r10:bZx x33 x40 x12 x10)
 (r11:weu x33 x22)
 (r12:wdV x33 x22)
 (r13:wjT x34 x28)
 (r14:wvy x34 x28 x10 x25)
 (r15:zFz x34 x28 x10 x25)
 (r16:wdH x35 x34)
 (r17:wqK x35 x10 x34)
 (r18:we7 x27 x13)
 (r19:web x27 x13)
 (r20:wdf x29 x23)
 (r21:wdf x29 x24)
 (r22:wfS x29 x23 x24)
 (r23:we7 x10 x14)
 (r24:web x10 x14)
 (r25:zGy x4 x5 x15)
 (r26:wwQ x7 x6 x16)
 (r27:we7 x7 x17)
 (r28:web x7 x17)
 (r29:whw x23 x43 x18)
 (r30:qVx x4 x5 x19)
 (r31:0<=63+(-1)*x4+x5+64*x20)
 (r32:wjT x24 x21)
 (r33:0<=x32)
 (r34:zti x32 x37)
 (r35:0<=x10)
 (r36:0<=x25)
 (r37:wnY x10 x25 x36 x42)
 (r38:wik x10 x25 x36 x42)
 (r39:weQ x40 x36 x23)
 (r40:wed x40 x36 x23)
 (r41:0<=x28)
 (r42:wdV x28 x40)
 (r43:wgw x12 x26)
 (r44:wdf x27 x30)
 (r45:0<=x42)
 (r46:wgY x42)
 (r47:0<=x44)
 (r48:who x36 x11 x0)
 (r49:wiS x36 x11 x0)
 (r50:wed x3 x11 x24)
 (r51:ww0 x40 x28 x12 x10 x4)
 (r52:wed x31 x10 x4)
 (r53:whN x36 x23 x10 x4 x22 x3)
 (r54:wdf x38 x35)
 (r55:wiF x38 x5)
 (r56:0<=x23)
 (r57:who x27 x13 x0)
 (r58:wiS x27 x13 x0)
 (r59:0<=x5+x26)
 (r60:zeS x23 x28 x10 x3)
 (r61:0<=x43)
 (r62:wnn x7 x26 x10 x4)
 (r63:wqo x7 x26 x10 x4)
 (r64:wlJ x8 x36 x23 x27 x10 x4)
 (r65:wmP x8 x36 x23 x27 x10 x4)
 (r66:wki x6 x36 x23 x5 x10 x4)
 (r67:wk9 x6 x36 x23 x5 x10 x4)
 (r68:wj1 x9 x36 x23 x43 x10 x4)
 (r69:wjW x7 x8)
 (r70:wfS x6 x9 x8)
 (r71:wfS x8 x6 x9)
 (r72:wdf x11 x1)
 (r73:0<=x1+x11)
 (r74:zlb x11 x29 x1)
 (r75:qee x26 x27 x39 x11 x36 x14 x1)
 (r76:0<=(-1)*x4+x5+16*x15)
 (r77:zhS x7 x6 x16 x41)
 (r78:zru x7 x17 x8 x41 x9 x23 x43 x18)
 (r79:xki x26 x27 x39 x11 x36 x1 x4 x41)
 (r80:qDn x26 x27 x39 x11 x14 x1 x4 x5 x41)
 (r81:joj x26 x27 x39 x11 x36 x14 x1 x4 x41)
 (r82:qyP x26 x27 x39 x36 x14 x1 x41)
 (r83:qYx x26 x27 x39 x11 x14 x1 x4 x41)
 (r84:xAv x26 x27 x39 x36 x14 x1 x4 x41)
 (r85:jOA x26 x27 x39 x36 x14 x1 x4 x41)
 (r86:0<=(-1)*x4+x5+32*x19)
 (r87:0<=(-64)*x20+x2)
 (r88:woF x24 x21)
 (r89:xPe x10 x25 x36 x43 x23)
 (r90:wdH x39 x32)
 (r91:wdf x39 x32)
 (r92:zLx x37 x44 x4 x24 x5)
 (r93:0<=-1+(-8)*x26+4*x27+6*x39+(-4)*x11+(-1)*x36+(-6)*x14+(-6)*x1+5*x4+(-2)*x5+(-5)*x41+(-1)*x2)
 (r94:bZV x20)
 (r95:zsL x19 x20)
 (r96:bZa x0)
 (r97:(0<=-1+x10+x25+(-2)*x36+(-1)*x43\/0<=(-1)*x10+(-1)*x25+2*x36+x43))
 (r98:(0<=-1+(-1)*x34+4*x28+x10+(-1)*x35+(-3)*x5+(-1)*x36+(-2)*x43\/0<=x34+(-4)*x28+(-1)*x10+x35+3*x5+x36+2*x43))
 (r99:wn7 x7 x17)
 (r100:bZV x17)
 (r101:(0<=(-1)*x4+x5+64*x20\/0<=-1+x4+(-1)*x5+(-64)*x20))
 (r102:zvb x23 x43 x18)
 (r103:bZa x21)
 (r104:bZV x14)
 (r105:bZa x15)
 (r106:bZa x19)
 (r107:qT1 x32)
 (r108:zdd x28 x12)
 (r109:qoD x16)
 (r110:zNj x12)
 (r111:zvb x12 x10 x3)
 (r112:wmN x22)
 (r113:(0<=10+x12+(-1)*x23+(-1)*x11+(-1)*x24+x4\/0<=-11+(-1)*x12+x23+x11+x24+(-1)*x4))
 (r114:(0<=9+(-1)*x40+x36+x23+(-1)*x11+(-3)*x21+x28+x4+(-1)*x12\/0<=-10+x40+(-1)*x36+(-1)*x23+x11+3*x21+(-1)*x28+(-1)*x4+x12))
 (r115:(0<=(-1)*x7+(-2)*x10+(-4)*x4+(-1)*x8\/0<=-1+x7+2*x10+4*x4+x8))
 (r116:qoD x12)
 (r117:(0<=1+x12+(-1)*x26+(-1)*x5+2*x4+(-1)*x19\/0<=-2+(-1)*x12+x26+x5+(-2)*x4+x19))
 (r118:(0<=-1+(-1)*x30+2*x28+(-1)*x40+(-1)*x17+x12\/0<=x30+(-2)*x28+x40+x17+(-1)*x12))
 (r119:qCK x10 x14 x36 x42)
 (r120:(0<=10+x10+(-1)*x14+(-1)*x40+x4+x12\/0<=-11+(-1)*x10+x14+x40+(-1)*x4+(-1)*x12))
 (r121:zqG x24)
 (r122:wj2 x21)
 (r123:wn7 x10 x14)
 (r124:jXk x13)
 (r125:(0<=-14+x13+x7+x6+(-1)*x16+(-1)*x40+x10+2*x4\/0<=13+(-1)*x13+(-1)*x7+(-1)*x6+x16+x40+(-1)*x10+(-2)*x4))
 (r126:zvJ x2)
 (r127:wmN x20)
 (r128:qTt x13)
 : False := by
 have r:present (jYN x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44) VXc:=⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,r15⟩⟩⟩⟩,⟨⟨⟨⟨r16,r17⟩,⟨r18,r19⟩⟩,⟨⟨r20,r21⟩,⟨r22,r23⟩⟩⟩,⟨⟨⟨r24,r25⟩,⟨r26,r27⟩⟩,⟨⟨r28,r29⟩,⟨r30,r31⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r32,r33⟩,⟨r34,r35⟩⟩,⟨⟨r36,r37⟩,⟨r38,r39⟩⟩⟩,⟨⟨⟨r40,r41⟩,⟨r42,r43⟩⟩,⟨⟨r44,r45⟩,⟨r46,r47⟩⟩⟩⟩,⟨⟨⟨⟨r48,r49⟩,⟨r50,r51⟩⟩,⟨⟨r52,r53⟩,⟨r54,r55⟩⟩⟩,⟨⟨⟨r56,r57⟩,⟨r58,r59⟩⟩,⟨⟨r60,r61⟩,⟨r62,r63⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r64,r65⟩,⟨r66,r67⟩⟩,⟨⟨r68,r69⟩,⟨r70,r71⟩⟩⟩,⟨⟨⟨r72,r73⟩,⟨r74,r75⟩⟩,⟨⟨r76,r77⟩,⟨r78,r79⟩⟩⟩⟩,⟨⟨⟨⟨r80,r81⟩,⟨r82,r83⟩⟩,⟨⟨r84,r85⟩,⟨r86,r87⟩⟩⟩,⟨⟨⟨r88,r89⟩,⟨r90,r91⟩⟩,⟨⟨r92,r93⟩,⟨r94,r95⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r96,r97⟩,⟨r98,r99⟩⟩,⟨⟨r100,r101⟩,⟨r102,r103⟩⟩⟩,⟨⟨⟨r104,r105⟩,⟨r106,r107⟩⟩,⟨⟨r108,r109⟩,⟨r110,r111⟩⟩⟩⟩,⟨⟨⟨⟨r112,r113⟩,⟨r114,r115⟩⟩,⟨⟨r116,r117⟩,⟨r118,r119⟩⟩⟩,⟨⟨⟨r120,r121⟩,⟨r122,r123⟩⟩,⟨⟨r124,r125⟩,⟨r126,⟨r127,r128⟩⟩⟩⟩⟩⟩⟩⟩
 exact (zwW 94 uCoq (zwW 17 uCor uCos)) (load r)
private def u00 : RArray Formula := (efCA (l (q (xuR~jV4~wgT))) (l (q (jVD~jV0~wgF))) (l (q (zTL~wir))) (l (q (jV4~whA))) qyN (l (q (wgW~zrU~wvJ))) (l (o xh9 (q (wjc~znR~zoE)))) (l (q (wjH~jVL))) (l (q (wjH~wvJ~jV4))) (l (o (q (whZ~jVk)) (q (whZ~zoE~jV0)))) qo9 (l (q (woz~zoE~jVL~jVB))) (l (o qT5 (q (wpz~wvJ~jVk~jVD)))) (l (q (Vts~wxt))) (l (q (VRw~qkn))) (l (q (wlk~zrU~jVD~jVa))) (l (o (q (VeF~qYi)) (q (wok~znR~jVB~jVy)))) (l (q (wps~jVD))) (l (q (wps~wok))) (l (o (q (wtB~jVB)) (q (wtB~wlk)))) (l (q (a (wrs~wv1) (v 4)))) (l (q (a (wrs~jVd) (v 5)))) (l (o (q (ws0~zlY~jVY)) (q (ws0~jVw~jVE)))) jVif (l Xco) (l VBU) (l (q (jV3~wiI))) (l (q (jrk~wiA))) zP0 (l (q (qUx~zoE~jVL~jVB))) (l (o qyr (q (xtM~wvJ~jVk~jVD)))) (l (q (qUx~wiq))) (l (q (whF~whX))) zD1 (l (q (wfR~zoE~jVL~jVa))) (l (o zTF (q (whr~wvJ~jVk~jVy)))) (l (q (qVM~wjk))) (l (q (whr~wiR))) (l (q (wip~jVu))) (l (o (q FWE) jVhT)) XiJ VRl jOn VXQ (l (q (jVd~wlS))) (l (q (qyk~wlH))) (l (q (xhA~wrk))) (l (q (a (v 7) wlj))) (l (q (zBD~woi))) (l (q (jVu~wvV~wk7))) (l (q (zUP~wrr~wmX))) (l (q (a (wkY~wv1) (v 4)))) (l (q (a (wkY~jVd) (v 5)))) (l (o (q (wh6~zlY~jVY)) (q (wh6~jVw~jVE)))) (l (q (wia~wh6))) (l (o xBn (q (wnS~wkY)))) (l jVsH) (l (q (a zrb (m (-64) jVv)))) (l (q (a Xcs (m 64 jVv)))) (l (q (jVd~qeO))) (l (q (wlm~wzm))) (l (o zuZ (o (q (xuR~jV4)) (q (zHs~jV0~wgF))))) qHq zpo (l (q (jVig~zMK))) (l (q jVsI)) (l (q (VVU~wt1))) (l (q (FiR~wsb))) zgQ (l (q (jV4~xsi))) (l (q (wir~jVt))) (l (q XnX)) FhC (l jVih) Fvv (l jVsJ) (l jVsK) (l (q (xSJ~wuL))) (l (o (q (wvJ~jV4~jVk)) jVsL)) (l (q (wjH~jVB~wkl))) (l jVsM) (l (q (wzC~wps))) (l (q (Xg2~zh7))) (l (o (q wxo) (q (wxo~wrs)))) zoO znY (l (q (zMK~wf0))) VL0 VFv (l (q (jV3~wiI~jVj))) (l (q (a (jV5~wiA) (v 0)))) FOh (l (q (a (v 5) jVt))) (l (q (wrv~wtN))) (l (q (a (jVii~jVM) (v 3)))) (l (o zpl jVsN)) Fef (l (q (wi5~jV1~wgg~wtN))) (l (q (wiD~jVt~wfP~wur))) (l jVsO) (l jVsP) (l jVsQ) (l jVsR) (l jVsS) (l jVsT) xDb jDI (l jXc) xNy (l Vsn) xt6 xqE xsZ (l (q (a (a (a jVz (v 4)) jVc) (v 1)))) (l (q (a (jVJ~qdR) (v 1)))) (l (q (jVsU~xK8~wkN~wng))) jOn VUI VXQ (l (q (zq2~jL0))) (l jVij) (l (q (qyk~wlH~wnk))) (l (o (q (a (a (a (v 7) wlj) (v 8)) wnk)) (q (Fal~jVu~wvV~wk7~wnk)))) (l (q (jVik~jVJ~qw1~wng~wi6~zO9))) (l (q (a (a (jVsV~zsX~wkN~wrt~wi6) (v 5)) zO9))) (l (q (a (a (a (a (a (a (a (a (m 38 jVt) (m (-21) jV3)) (m (-43) wpx)) jEh) (m 24 wkz)) (m 34 jVT)) zOS) xp6) (m 32 wnk)))) (l (q (jVsW~wkN~wph~zO9))) (l (q (jVik~qoC~wkN~wng~wi6~zO9))) (l (q (a (a (a (a (a (a (a (m 5 jVt) xrA) jY1) (m 3 wkz)) xHj) zzg) wur) xN6))) (l (q (a (a (a (a (a (a (a (m 21 jVt) VS2) (m (-22) wpx)) (m 5 wkz)) jLI) qe2) xww) (m 13 wnk)))) (l (o jVsX jVsY)) (l (o (q (wsb~qxU~jVe~jVG)) (q (jVu~wv1~jVw~wvV)))) (l (o (q (wuL~qAN~jVe~jVG)) (q (jVd~wrr~jVz~zlY)))) (l (o (q jVsZ) (q (wxo~wia)))) (l (o (q (a (zlY~jVY~jVd) (v 5))) (q (wpx~wnS)))) (l jVsH) (l (q (a zq2 (m 32 jVf)))) (l (q (a (m (-64) jVv) (v 2)))) (l (q (jVd~qeO))) (l (q (jVw~qpt))) (l (o (q (a (zss~jVa~qpK) (m (-4) wrr))) (q (jVig~qdW)))) (l jVsa) (l (q (wpx~wpe))) (l (o (q jVsZ) (q (a (a wv1 (v 4)) zpY)))) (l (o (q (wzm~zlY~jVY)) (q (wzm~jVw~jVE)))) (l (o (q (VJF~jV3~wkz~qTa)) (q (a (VJF~qRw) (m (-2) wzm))))) (l (o (q (FYn~jV3~wkz~zdo~wsb)) (q (FYn~wi6~jVe~jVG~wsb)))) (l (q (a (a (a (a (a (a (a (a (a (a (a jV2 (m (-8) jVt)) xHb) (m 6 wpx)) zwM) woj) (m (-6) jVT)) jlY) jik) wkw) (m (-5) wnk)) jVH))) (l Xav) zh3 (l (o (q (qov~zlY)) (q (jVv~wv1)))) (l (o (q (xsd~wyv~jVO)) (q (a (a (v 7) wnk) jVb)))) qzX (l (o (q (zQS~jVb)) (q (jVF~jVO)))) (l (o (q (FiU~jVX)) (q (woz~jVm)))) (l (o (q (jV0~woj~jVz~jVG~qxU)) (q (qin~wkz~jVu~jVJ~qTa)))) zh9 (l (o (q (wrF~jVZ~xaj)) (q (a (a (k 7) jVn) qDG)))) (l (o (q (Xdu~jVE~XjW~jVi~qAY)) (q (a (a (a (a xMu (v 5)) Vvz) jVh) qPF)))) (l jOD) (l (o (q (zM5~jVB~jVy~wtB)) (q (jVk~jVD~jVa~wps)))) qqa (l (o (q (qov~jVk)) (q (jVv~jVL)))) (l (o (q (qov~jVf)) (q Ved))) (l (o (q (FcB~wzA)) (q (qvY~zco)))) (l Ffu) qhH qFy (l Xku) (l (o (q (wh9~wvJ~jVD~jVo~jVb~jVz~jVJ~jVY)) (q (a (a (a (a (a (a (a (k 1) zoE) jVB) jVM) jVO) jVu) jVG) (v 4))))) (l (o (q (a (k 34) jVq)) (q (qU4~jVK)))) (l (o jT8 (q (qf9~jVR)))) (l (o (q (qo5~jVN)) (q (a (k 20) jVI)))) (l (o (q (a (jV0~jVk~woj~jVz~jVG~qxU) (v 4))) (q (qin~jVL~wkz~jVu~jVJ~qTa~jVY)))) (l (o (q (a (a (a (a (a (zFN~jVB~zoE~wsb) (v 4)) jVe) jVG) qxU) jVN)) (q (a (a (a (a (zHA~jVD~wvJ~wt1~jVY) (v 1)) jVJ) qTa) jVI)))) (l jVsb) (l jVrD) (l Fx2) (l (o (q jnU) (q xAi))) jmU (l jVsc) (l (o (q (jVy~jVr~jVb~wkz~jVu~jVD~jVY~qAN~jVG~qxU)) (q (a (a (a (a (qNr~jVc~jVO~woj~jVz~jVB) (v 4)) qRw) jVJ) qTa)))) (l FfG) (l (o (q (zpe~jVx)) (q (zBg~jVW)))) (l (o (q (a (k 23) jVq)) (q (qk9~jVK)))) (l (o (q (zF8~jVq)) (q (qej~jVK)))))
private def wiP:=tree85 d (rL8 [zG6,zow,zuT,zx2,zBj,qek,zzC,zqo,zAn,zqd,qd8,zHB,qdZ,zHI,qeP,zUe,zwn,zDz,zAj,qga,qsK,wwK,zhv,zmj] zG6).get (rL8 [((fun t=>jU (t%268435456) (t >>> 28))),(uCo),(ua9),(uGP),(uMn),(uHC),(uBs),(uIh),(uOm),(uUV),(uI3),(uHO),(uFE),(uAM),(uOM),(uaR),(uUn),(uRN),(uXM),(uHc),(uAi),(uaw),(uBC),(uBD),(uHV),(s 4 16 31),(uPI),(uFL),(uGO),(uJu),(uO),(uWc),(uUK),(uYB),(uBt),(uNC),(uYH)] ((fun t=>jU (t%268435456) (t >>> 28)))).get ((fun t=>jU (t%268435456) (t >>> 28))) 8 5 6
private theorem uCot {c:Context} (h:known c (follow (follow (follow (follow u00.get 140 false) 23 false) 105 false) 6 false)) : False :=
 Gap74.udq (d 83 (wiP 0x8d4218cc2753c6b518da7f57eed1b45b882e226d036930b8bc181cd047117b83388cc3d0d2b01986ef0113f4a112c9ba508ce879a16e34af0e259383d46a5c6c03b61e90c6e10dffe0127f0205fe1674076ae48c1d8821bf13ac65793c9593f0b8810672efc9df8812bf0efc47789df1f9586ca63f2b0a79d633ac495b093439586b892cd4d90007a45fe5fefc517a42c85441b907882e493f07513b4927504158ec8f4ec0fb0412320d20d249c14331ef8a05f5aa45ff0dfaa80a0004036424f4530db9b179314038fc5947e22038a0486f44643891a1f18462b9d9fe217fa5340f2908c3c3d9242b008c748753db34e1650b185842c90a0851f8658703f0c9b098e3a285a1c329f6130724d4d0cc07a31b4feafdda368b7105c44da06d26171783039a08e22f706711a57a1a560330dde0227e942259374a119d0f342dc695e1c4b2707a8d4b8d8077a431b84ffe853fa972032bc00f1030827e14c33d24d39c32c8fc37c43c27ce58dace5823ce3d54c34c24cd4c0497bfcb09fafe3013e90ff83ff4b9032f80884188a7127e53499e24ba7e14c24b81e17ceb18d7758311e2514e2538a6bfac245efe2a91d6a9bff439f5e908920417f2a0123a6a9945e0486e9c839a2ada8442e00cadfe44fe660b2a2971240e8489d1925824c2512a7a0a27617c014998353b003fcd8b1c0609f308a89e446cb803b185bcdc3c8b0783f13080bd34c5fc3520804d85e7fc02efe7fa3703f26767178001a0e8aec2522f864fe217b735b0409e590142066a785803af4c717f0d476db0bcff805dfcff46e07e4bece2f00033bd15d94e45f0c9fc42f6e6760813cb60a840cd4e8ac07b933c5fc0d7e636b8fce0b3f9feec3e25f67b80000cff457473117c0c9e715adcdec0672be1286e0429d954a1e930960b17f83991519b16b1fca1c5e64d82c64cc996d99394f2b7632fc3f30702f9d479b93c7ca509fc0ce201d014050603150455c8f0dc4309c37669115da3482083697ed7f1044e8467d0a1c7f0067100e80a0283018a820f26b91e3b80613bb48d15da348b7833dfc2ca8a58480395227659ff05591a8cec6d71fa4127f17ec82ea72e2ddb8822a3d4de914a2cdfc32ae1c45c2107db92e6b4ea3c7ca480ff039c411c608c178c1316c0cda88a0b41d44384f0eacbd133ec6b10c2a3feafe2385ca99994ea3cf3491fc1cc80e2110b9818a3f2205b4421b8e886271d19ee4799b7c52e247f97e2083ca911a25ac5bfc1508051460185408ab04a04f1d800c23b8545d1c113a2144972c42048f82eefe186452c2581cb7f82a100a28c030a811560940c83b00184770a8ba38227442892e5884091f05ddfc30c8a584b03850259) (d 16 (wiP 0x984aa0826165184bff4fe208fc52d29609748d801c68685f3047eb1e08f2022c113be0135fd0d6f08fcc104089df1098c3508a5c5a03ce97d3c7a5213fe13ffa10e334cd112ed2b308b8ec60de01163b52c2b0300c3ac2146790ac2b66d2b43c2bc162609890d70c942ca8a786103ad8ffe14ff63a0b278b1047e1b1fbb524bdab605fec10be2dc0fa0f68e098131bf11e7c4dea1b37bb4a6871e41c2392624c4f057c3d50d39aa11c40e85c999d52258da8d51a2ff6f9a89158284450458fc3440531891c3a4533c4814d1dc0c46385066ea144b8c56f8943cdd83526a545503c52e2ff8ec435dc0020d8323a6474c8b3fc0b4941f23b2abb32400eaa025d34bb27f83e039df561317feff5f7fcc1ff09ffa3fc6e0f21fe03d8bdff239fe5ee3dc79fff1c7bce3ddffe3ff8d9dff3ea7fc8fe23f8fc1e25ffc791ff60f25cff5b69ee41ff0bffb1fd47f2753fe11ff2e1cb25404a01cffafdc5ff0339193c6073bcc8f761fefc3e822eb5c44bd08bd0becaa79a7fa4338b908844f1ac154505bb52346187fea9c41c3c70d3860061ee2e2171b9a1dcc217d42178042f43e59f1ca42173d4a52f735bc42f9a98050228029405cf60e422991a40f3a163713ffd14fe2e8193c3104fdbd33029e2e205fcfc40bf478be205fd0d1715c1a0694319c7f39407f4d3e197e0b95c098a6139fc34c6a806b03bd290ff83ffbe1349a0ca6bb205e261b0982c26d4021d42e5571a4d0f11cdc041202a1cc12445362501e08bfe8df1482b204f01b33a2322884b3cc25062e3fb451507075b111f8a1d15f641d85280010013f89eaf187fd18fd3c24f08830f164749818f4f7378011652a051870391220698289d4a974a14de94034c5c6202110148e760d29a9e1900e445826a317fd5da427cac9eb0bafc0444451fdea703b350e1fd558ea5b89f87ab0514d49880079d2fa78f496421efe1efdbf183f04fe47d9fc87d14fcdf8fe7d0e7fe67cebc3fd8efcfd4fc5b85b8fdfc497d96f97f238f2cfb0f01b1cbb3f853f56e56e4f53f05bf477538f7f3deabf183f13f10fb1fc83e94f141f3f4fa1ffe29f35783fdbbe3f53f0b705b8fcfe32f3b789fc8e1e54fb0783629767f0a7e96e4b727a9f8b7a8f09f7abff86ff57284432786cb8fd3530f57fd5507c85409970300c32c420bca53590d5bc7e9a368708ad05c8c2309fe02ca2f25d0b933462ffab9c84f9593d6175f80c7e73fdd560b410bc9e260fe023b50a5ceb715ec600100048fb61291f1a8431786a3cc05c0725f0dd7f0510e324adc9fffe0a704827d32d192aef26f9bd0e4f379307da497089960b0992570c9f64dd2bc9262b724844ddc044ee4184c0cbf0c3122019c0ef4a713767dc0ab27a63f5c93c73e5c9bed92f130b21653922f066f8cdb13ee3c49ab7931357e44e3998700cff15cfe2786a7e412b95c1f65618f67d316241682d9045c0bbf17c13c8a44df0624af88947228d017fe261de75489609a35082e2ff831c86b685a41a2de5723a67ffd5f07d0033d570040243cad1bcc51b52e9a5cf38dc2e411044fd405515cde2e2ff831c86b685a41a16e4e7474cfffabe0fa0067aae008048795a3798a36a5d34b9e71b85c822089fa80aa2c1bee2ff831c8d45b636b91e67f1fefc3e8037adc020247a0becaa79a5de6638b908844f1ac1544a338aff5f7f9a7fc27fd1fc9c7f0158bdfe473f9f9ffe5fff1ff89e5457ff3eeff81a0d7c7e3f25ff978fd2e7f5b6ffc77fe23fc47ca3e23f232ffcd86a894e0f8073febf117fc116464f181d6262469fc43b0080fe2cb1fc425f5a63b53f1222c2cffa61103ed48813a59) (d 22 (wiP 0x9846a10c68ceff57028755382723a0ece79921188bc8fdd84fecf09e771a471a09c7a2a74baf5b89f81a7fe8c2735e88c92b584d2aa313dfdbf1112789e4f027a57058c3a2389e83a8e36ae4031ac1123c1f198541f107d0e1d20aa8fe450f30b0728d4a8b8079d63fd19f4f013c020c6de43ca9556a502a842c245e0140a841e0085265110a10e4411bc89c229149ef02a8594d500b60723365546abffa202c4ab28dc32ac0aba81718b681dc832879f2c04073c802ac0533762ae98f16c835a3e202cc05657460e5229617c0f28822bfe83700be005818195087ff95c0e1b241f8040230652b5d82c20ae50848ff83844cb3051114d89c07a23718fe73ffb204e406f151d22b6fdc7cb483eb7ee83220f5bf69ef1a42e3490700e13a426610e7ef9cfe3314f484d89bd20f78183498ef21cfe39fe6e7f83104880800394007607018c818b093407ad37f113309881b7f006208c43257887aaaea80ee80eea07a8c1081d839d8400a487aa049e87a9f6002ea92c681d811d863b010f8cf92166caa8d5ffd11589594986560575028c6d04641d088ad6280f6e054508af18f1b20ea3e22b0053fef0c188452a2981e714494413fe57fccd3585e7e03e9484931f4d79a27568f213a6d7a606d212f3cc8545e689c3c8b3db2f3c0755cea45e51f3a6c2f33fcb3d33fc27f803548a6c7603ce84ff515f2048033215041a9254888a04c242e4c4084b01046510448790826906b064ff19828a8a684f03990b24419072006b456391044c20417638ba7c6a0fdcad7ca5c44b1a3eae0e7f30184d8884e073a2f) (wiP 0x132fa3546163fefe49a84a649858e3f19d943506c8b36f7d5ef07bc85910b09e678858659999434ba99427b808686795d435bfbe067905841613e9761be4f0863309d4f1e9481ff87fefe7518088e8d32abc9f9610e5e790086eeb030187f0109f603b33bdae21c2c8c4d130fc27e1463f745ffe1bfede83a940b10e20bf5693e7530fb05de07fdac3f1fd4d78320cad4240825db224096779d3743d45185e4c9324f065865430c6a886f03a122746496552c7a3fc14c8a8fc090bbca7db0fcc9d07888f42d8181a42095998b3ca3ab7c0d88bc59191a78b41a898efff82bc8d47f0a219dd20923dd87fba0f88af9eb70381d1e82ab225d229459bde37115c5c8e4a110fc5f04515a2eff2f7d1f883210a60e1270c0b81c7f3e70be0004f487d3a3f3ad0920ec1044c402503b9a00f0651a9d52211668c22ffbfa2d55e0af245845cebe635205998c8f9b60c4f712189414a215852885257884374140148abd2e633f8a445248510afec5267086e82861c9353e3c81c687fc63ffdfcd9d449404948d9c011cc92cc804811d3fa16ad0a0d0ac766506ea3420342906e424a306e44380872224ac729727a1c8a1c941b8a4b98d099e0dc8870c4186a7c8c03b52296355688dc2bffdc3f54d0c3f7f4fd3d7f02ffe7fe25ffa3fc5ff12ffe34fe674575fc13fe09ff93a147eaff8c7ec09afa7e85fabbfe2ff84e83393a9c9c934e0e7f11f947ece47fa21e1ef421ffec7e4e3f3b8fc0749ef904d3d31fbec7e49a78fd9fdcc7e4e3f2b3d179bb218ab0c55a73d2830b919760c361d1f8fc78744d7c56465d232e4f466ecd3766398a418a0c6620ce0e5122325c0e4fff6549ca9daf8764e2030e9e9957cf3a7956455ede475d62fb21117622ed3d65005cbeec01b164ebe5d89c02b2fba5f7358ec86d90c9bd2014033101c3dc1cffd067f0c073fd3bc038583a07f8c1d7f8c86107001bde7548a34b7f276b12c94b025a7140820317201a60b26b6405906ed111850453b410413b43e011d84ed4bc5ce3b00ec48203b600ede6ed67804761872514f0ea077a1ff07fc9d86934194d0f0bc4c720b099dca2012389c3a220881dc693488046e10dce59a221849114f0a20713bfe1affe421631d2c7429c62f0b9d0fb7948605b9a3e2979522048925e210855620808428739dce73bba5e1438d66c55882030f4a29c1b80f04cca1e957009e0ee6009eabe266a0e2684928a551414884e32ae2e655007e66084de87e05554cf2c24bbc59e029e17718153d6bf5683d89b2952cc582c89260d5582c32cc053c62542b7a4f6059ab33d584d7385981ac201812310203dbe45)))) h (by decide +kernel)
private def woV:=tree85 d (rL8 [zG6,qeP,zBj,zow,zqo,zAn,zUe,zi9,zHI,zdD,zkV,zfs,zpH,ziq,zjI,zhs,zst,zHB,zpM,ztJ,zwn,zqd,zcw,zqJ,wwK,zzC,zqb,zzW,zvE,qdZ,zjH,zhv,ztj,zlr,zve,qsK,wz5] zG6).get (rL8 [(uBT),(uAF),((fun t=>jU (t%268435456) (t >>> 28))),(uau),(uXL),(uAb),(uCO),(uBD),(uCN),(uZ1),(uJR),(uBs),(uBU),(uEe),(uR3),(uRg),(uKP),(uBR),(uBF),(uSA),(s 7 13 6),(uI3),(uNB),(uRu),(uLr),(uAM),(uAh),(uPT),(uEE),(uO),(s 7 16 5),(uHN),(uKW),(uO9),(uLH),(uBl),(uWw),(uLV),(uKS),(uaX),(uTb),(uW6),(uMw),(uWc),(uEk),(uIs),(uG4),(uFr),(uE8),(uYr),(s 6 12 7),(uHZ),(uRQ),(uXk),(uFE),(uDZ),(uUU),(s 5 10 12),(uHD),(uWQ),(uLa),(uLp),(uLo),(uAy),(uO1),(uPd),(uXp)] (uBT)).get (uBT) 8 6 7
private theorem uCou {c:Context} (h:known c (follow (follow (follow (follow u00.get 140 false) 23 false) 105 false) 6 true)) : False :=
 Gap74.udq (d 149 zG6 (d 95 qeP (d 146 (d 163 (d 145 (d 24 (woV 0x9d3721effa26479fa2f1114271c7e2287e09100090d13990d2a5a5492543952037489b1dcdd938f00cc21b9037006610ccc087ba78d140ec876ee03750e1b984566a748105e1023ce60047344022e0801e4211d2b08802660047344022e0c80e1207) (d 25 (d 148 zow (d 130 (woV 0x275309e4b2349af44953270594a1e56aa012b1520fcccb475fd7e34144c1f8a02aac4775ae88a6447d8cdb14408f313a901b3493ee9065f202d19008f9199db29185a25d14df6778477f88dfd084868313308ee1335cc46bb13c91ae4020704fb8626fc8e40d72267c94184c23c774c2e9e3e1be96683a2b23f1d6591fcaabd287fde1a23a2ac2dca9688caf50c8588f953616004ffa28c2d9fbc1646188ecc6421c87824f16fd5c9183f420aa635ac461c8ec0049e7e62910f7d750f0cc07be520a1bd627b08493d906487be3a7fa585c1fce69d5010473e9e3f86fe967913ae4771b3cc1d03808773bcaeaf4acf833efc8f67a346dc1a3be4e800d06f95cd1cf003a7d670473c985eeb11ac47fc1b0e43b89a0d62a43fd3f72bfd7f52e44b13cfb32c0b4e41c1fee01a90776cf91dc6923eabb943f9fb88643a9f55b89a37a0ffe8e5bd2ccf713fe04391a89563510e164798fd568710f836dbb06d8f0f9bd3f3116f0e1b65cfef2f98514d4d8b40bd4aa962ad04a91bf9ff2d108d053fd8a3a290f01d11a902920640d1b2b08d6682d108740a39ff0d1131b9bf1ff47c68d0da9e28f9fd216745383282e7ab3f0ee059e1dc8e3e1be4f1d278eb598fe555e9423aba24b2b666b24b2259e97e59625d64ecc004564aeb20b249d6ecccf1561fdcafca3fb6388ce725ffd6876226c8f333c62bfd0aa4558aa2ac8ee95ea3ccce709c68a089b1a3c0880898f8407e1988bda918fef9406146363c3182e12ac339817a3bfe43f90858642662643cabe87f1113ad80c06290913a4b80ede476256913a588c469928198059114e8b40b9e8f55ca4581474ee4be820ff5fba0c5a3f180d4e4798fc2bf92dd103212bbf921107f98dd0e61974fa084917ec4cff8147e9e17c27907fd7d7a0715e3f0e01cde9cc33f1e4c49aab23af03c078a79df2768ece7a3d7abd791e23c4f7641476318ae37e1d42605c6683f5f44c138004c751908e17a66083ba1fc7d0cbe8d57a67d259602189e424050c972524144cb21a01fa0b88e6a624e07b89ceeb8bfe8315cf830cee9abc912555044785a5b84751d57fa87e13d14caf384e2e92662687e5a5f3faf17fe3b8875ce61d978fc981353891fbf2a6abda9a1542a620de4c498af43d33ee0bc8500a3143f2ac2b86e524a4684522070ff6bff821788b96f41522170038e3c27676100a9d4d860342f3b7447acb800e27c180b98422a44725582ad91ef2e12e8c2d008786b05c8691fe34e24eced70b7256f91402711359fb41ea731add96e3cc8e7ef380048bafe7768bd2287f07f577891dfe044362d85e423b5fd5e3187f42a8f4b15a31f8e0aa9c31fc2444b6362258981a0c8be83aaa3f1c554b912c8cfe991a62884f92fd5c102cd79fa4a0b68ca72da51a500104198e8d5ed11fb488b54d5eb625aa72086564d1ae487fa35396a9d3c1095a61e935303402e27f57b1dfc188a9a6c5ac7f2af41fe91c76d8e38402062892b23f9539c6cd0e44262183e322a221253) (woV 0x268d26cea612c7a17c67fc0cf841f04c42993cb26d05458cb4bcb24a633ec79108b3908c3883a3cb5b908ef859cd4a09e0ba99b820fd5d71abf1988828994eb10602b844915f36cc993ccc3228367283ef492e507be16635282502e2c6b272b54ea8081e87bf1ffe8dfc8e421e4593c589f48e3f4e04ccda1c9988fb3c70400807e044d85f336004559dd389311efafce27c101291103f3655cc6d39ec5481bfdf7acf953fd7c4df14c78cedcd4c14cdf36020fab6774d59f2b89fc000001cf9343d3a83b9baa3e6c441e8dc40d2e27f4004004f7561b8df2112fd9b435f1ebfc4710ab44c2b23239d14a472e4454b80238e684acaa36b28500680d10ca73a3ac889beca233f946174d7291e58a907e665d24d2febf1a0a318fc5014dee9863fb4b95b40854453223ec6a8811e627590366223dd43da16911f233fe4c2e19ea2f9997493778c6ff428c66d18a77748123b25cab220222862d8d510316781799c8f750f685a462c8cffe12662b92e4a722dfabba307e43bc082e98f8a7404158ceb800a72c7e11111d7519122392848659ae6f5c404b911c74ff296262c18f9fd5e746efe0440afe0845f4cac2c844650207f52c2c3f4765422301162b0d9d62b0c540a93543612af2bd4a9cac3274fea855263417e23faba46bf888854a8b08c510474a812f1319145a9628b060500add29728b36113b8c8a62416e4fd5c2335f811c23e094af4238214408cfe4114e8623ba22a68478a98c180048726f9144b9534ec5862915e401480d00e04882aa0940a14e22125ef0be132828e0b709001fa9580d13e29))) (uO 0x838))) (d 157 zBj (d 141 (d 158 zAn (d 164 (s 7 16 5 0xf00508003815079000f6) (d 144 (jU 15964953 0x111fe357fcde053e7b8811180447ddc4099e99016c03575292e088eaf04470d06987d0526d05a0761fc06ae4145e997d3) (d 110 (d 106 (d 122 (jU 14983833 0x3a5f87effd6385a8131898e46a045050980ac2058890b590cd2459016421a018e3de8b66cd99fec75920e4866cdbf) (d 25 (jU 12786328 0x43fc43fdbc25e6118c011e813848eb98a3ea5fd278c216fd478e44022641ffd63823ca28720913) zqd)) (d 83 (jU 14918428 0x227f07fffb8c2242ec5dc8243d5ac5d4c0ac84c2543dc6450059e420498138c980204203b07bb5890ea2f2624e3) (d 22 (jU 11704987 0x2bf89ff6f28845051408c4de95025e26323ec8fb0108c0a01310880e3137a50897d9fc6453) (woV 0x98530794ab53d3020a6fe1fffebdfd09a06d0369f9359c52331475eb2dca624f43041b04223b90ed45ea8501d918441086a0309359562b316730918587682f7f0418c083d268888005eb564095887fb107541017fc3ac50116582c7e86b8fd0412384007104109e847b1308c4047241a9828d49fb91cbea05108f2267094d86255e326be1ffb1df85b88c0bfafc6828061187ea35c0a029bd102c5f4b9024091f6090d7b198a3435ca6f118a4121ec11a5cb3bda1690d79199c51a49828c6a9c7d05dd959f827cffb08fe1ffabf68481c1d80b3a59c12009bdd04d4e709c277dde43bef67690ef28bc763382073876469fd34b8ef9d99ed29d86e53ee16e6b57966356fcafa78c4ff0c9000ec1d64cb749049ba21f2b151236312cc5e10f10e8fb1743e23c8cc227088cfcaf9913752fb3f846c6651ee423d8f46571fc380a8590a498c8001bd0ff0ac720802f2c50aaa43102a74a004a871146227d858fd4fea4c62b27fec3dc97c4bd49ff843ff50c82c03011c1d485c22c2ddaedaf48ec4780743dc0ec50511cbdca74875e5d005af491de74c1a7043e3382e3ef0c2f147d9c8c25fe1c9465c097e51892812b018fe247e464616962f6114f812f8972b123c5a92fdb00c93b053fd9a89dfece2cff605926388ce33c938658f4c7963ff08e285e6a15f0e3839b1484ea4e49262645843bd1852bc5cc5de2c8f660d7f160db090ed85a535c95d2de7db1a12615483982ee6291df238c3fd27feb0b245e0e88f9c9345ee88c65ba852ca8184430b3e6b8b6d14765c7cbd783b0d1e11c335926b08e898d36592096cea4c7df359a1c914444002e463f4ffce604613fe1ffd5e3d05c16c23c19c896d8b8039bddcfffeb76210259e1ad42d63d75c02c88cad88e448c8abdbd950e7207241691e9742763ba6ebb64b11fd61bf87c9811e34a06100070b20bc0b4412ff0914840882e9e8b1838914c87c0bd1e5feac4f53f5fd43ba43d03bc645184043bc1bad8ee8ca88fa2e35b531c411389fe0eea2a3fd3f9a13c78ac97d7ad16cb70dc371e6bfafab67f8ffffc98183b80d5cac86bd26ff1ab369c691a447e047e091c7dcb88fe0afd389b24e2cdaf51c9bb4e6c1b3fddfce4347861c9110f20bdc0be1bc387afdbbfe18c105c12ed9b91819dccecfe4f63e9a0be5d16eb8bdc5cbe5cb7e609a13cbe4d64e3031fb9fb1043c20a4a8c6805d9b88bedebf87fdfc4082c0239622226f93baa9185e2cac45ad42f226a066a9f9454bd9fd584a2bf313ede9fc3ff7f1020b00468c413911537c9de550c178b031f23da8375e4a8a9f9454bd9fd584c49cc42fb7a7f0ffd5cd04082c011a11b111537c9ddd4cc178b2f23da82f4e4c8c9f9434bd9fd884c2886a745405c8d7f418f4fbc1bfe33fefe182e0b9920b85e218de6f4cef4aa87582a078be475d7b29c923310e0c769a168b82e6380e3f5cfe911e618635463782e3a50c8023c0423f4eb25887f27aeaff5e757122c070e06152c3c581676ed074108e38ba30fe26b98246f45eba97f7bb131e96f56c24e4a685a05c6f8ff667f5f2846898023950dc1027725c3c12c463cc8e48c5f18502b72bf27e6943c4545d5eac17c8fc7fefc06286a1056838de1d81f2fc3c0ba09dc4745c13c09c4807908a4382688ca23756c2864a7c5805eb812b258acc61ffc61ff1b864823623724900c0ef231016a14450a252819b8eac524c9221401446505376ea1545924a794094461a845363182eb26be0fff0bfdb6211e22863008f2146280573a17d12a25024311e77a2318645c4204d0a471af8e9034be3606210c2da1f5fb58fc21cbff8dff575a0c160b368857919fe677063b83b88439f91eea10e827c14446812895ae4f9a152f73f894a016535403302e9d9c186e2ccff0aeffec6e11dc08d811b38ee702ceddb81236b230e370bfe1b0d0e38e250bfe29dc42a11264c8696ec883a20d141a671d912885410162274020a04404282f524e1e84c7a7a0d9bcdb4ff1fa7fdfdbfc20e020e07edfe4747430361042f788388f58a4085ed6e098425f396e3e50478fd5cb7384b239f373f084b184b68d35042f68e1ca4773f273f68fd5b8930d4f1260b8f2bd64b12cfeabe91723979bbfc397410c043f06634af32e81747e3d56e9accbfab5a2091450fe49fe586475fa93fdc3c95e64ef10f1878abcce51610a5d7e975798f683bbc27e3e0548ff87e200b058e860007206503f81f878c7e688540fcc86a4208ee5c48424bd52f21841114f0ac0b95f782f51f8ffff018a1a8415a1dc7f8bd1e05d04ee4749b009e04e2240268a378fc3691944dd7e4d850c9108b00bd28408a0ff8ffe86414c57e25a48840272910179414327201582f5ab2083d13e2e175997cbe529880041d01af00006f08094e0399808ca5632140c734589068e2790888ee9049190a7f2b0b87f90fc05e8c1ac50efe6ffbf1162c3fc843a240cd9c9f81d970271f6419dd23b00011806781fc242264776646d43c9110403768102185909530e00b9c918403d47f81ffb026d3e000494a1bc042012256181282e2f7420581fe0ffadf1369e0012a02d0f05f6043002810c4612246261b82e3a4aa404e51fc3ffbf883838fc474df24f340250090223e3a3a47b5d35164c05151d37904a2a5ecfecc164353e2b02f8bebecff3d3ffab45d27e4630c7863c7c6320775cb8263e779d80fef2f7139fcaf671f0779793e34c1a607bbe560207e79de6f8bac5c6c9f5f782883ca21f3dc9ee58b424a25424702e2ce2c1fc2affd232150470473950812b50a73ee0206b006047c63858895ae381589185713201185181383c38fb5a89a855a9eb866841c745403902e5598bf1dfefe40783c7e41c15c45227853aae3f8bd0857a03c08481400cec081421e48b23822a0452453a0c4416535403002e5a225f)))) (jU 13834909 0x337e23ff7f780808c356787e1026d195c09fc04fa9cc12f0890152bd2fc61e938242100e0b8d413e3528cfea9c86))))) (woV 0x653c86521e83ff0ffdbec5d48dcad550c1d0e62e42222e667c5fe57d8d8bb1f84d7e144352e2002ede3fc260ffbfd17c040202f310f1823f868be70a318198021c2bf6a70b517e8d79c13fe277316592c13ff8659113fc89fe51e31a919d7ecc806dcb253d3fcc24c45384282e7a3fe41fe00dadf8580e881ecc01be0320fabe2ac20b)))) (jU 18225813 0xecbfdbf7a45d949eeca1d963f38c1263004139c1513724d96315518a018a6bab485699ab4a7e7056fbd2875692ad33)) (d 35 (d 16 (d 83 (woV 0xa54c244dc6b2714dde9edf9f417f2076033bf0c3f0a687041482563e8c52fead5190270027683ea936e3e53632e5359a8997932f3760be83f42b2f0bd5bcc3b362624b0f3a58f7ff479f8590e208781e0fc13f926079b2c809b4e8be204da1c4f1063d9cb4bd2f65c2f24541df4f24af785edf5c5740d31a9f1a017654e50a8341a354548c62030874c065740422131048bfd18a5fd5aa3204e004ed07d57222c791913c66a4f6943ec5a83f42bb1656937c3d5de75631ffe891f82c838810901207e04fe24c091b165348e8bd19a41c47881bf67168451ab2306a45d411fa7892bb506aff2241c7353c3482ecb3aa446a10eb461738d97fd5c6b273c455555415521540165eeab602cc2d1fdce53aa38673a80b0270b1d55100800530081551fcea570b56e0e4f8700880531051a9c1dc177382fdfc5dffd5d4d0340081e0081ef14c3524cae8a3fe720111cdf3011181816f102e787b51b5535f701b27b11e49a07b238170d3d14aef60f6c36a71e33d21041aa221817ff7629f110183c45e076620174a8ed09ccec103213fc478ef22028c8a5fb2b7afc3c84a31216f51656e35a8c3538e69fd5c8b906c8cb3427b340cd2c3e4c0918f61fea720b91a94e617234dd0c2e472b723e539253394e129d2e3d8af29c25395c527f7e20b35323b82e9c50a8746a8a918c40610e980cae8084426208967714e14dbe7af5e36f1705fa0e1b0677c61f14d0c215020898985c0bd18766aff566b5cf255272a8559582c3c5a3e3b4275d553c32275c582362275dbaa90105807d605552c5a57551552b258e18090143c3524a706f05dc67426a44b1ad4615e47f46be141f0783849ac241e726b002bc8d0298c66d405e1e564e12a7181787826d8454dc0d69b2712c98ec9c164e702711a19b559382c9d40ee9f7f136229a208177a36904970faf5a104e4419393b8c211162301a7b4694fe2e1f98785111898720bd185791fd1af8507c1e0e126b09079c9ac00af2340a6319b50178795938773c605e1e09b611537035a6c9c4b263b2705939c09c46866d564e0b27503ba7dfc4d88a688205de8da409f83ff548121d1040c29080cfd14a7c2a3c61e12346221782e5f034ffb5f0e1ff03f087a43c1a6e4f3af8acc8663b301f846481095f0841b0ff8418994706083141bd3d5060835049f308104308c61c8043e3902ea2d2ca223a3f) (woV 0x52a60268d0ca45087da3711abfd5f5903f66aa9a03455401576d5859ad1ff11f9f51e03c9fa0bfa08d0eb006bdeb034975aa7d02169c3eb206bd8c0e38b275633ffd14fd3c30d43535cc3104fdbd33029d9625a9aa300c206b8758745d7b01c91158183a0114ba685aa20891c725cfeb11e61a635463682ecaffa3d2c0503d2af89b038df8e838596e122361c1382f087d6e0b19f672e80c5f9dc08640d1ef57263f67d37f1f8b7ea789f6c64213db081fe10c7f0d8197c9a9c40c3e3dadc566fc67d9ee831099720874345cd5e63f67d18f07f263a88fd8c74843df204ff0439f90f865f9a9d030f83dedc556dde586a43255910b250299da218ff045010d6250fc13f91f54321b317a31fce3c3dc5ec897caf8fd73775e1e22a2e1b46a439ff5a8845c5928436419a821c27a4e3943006e69130ac00599d89fc2b788b8347fd820b330b3229814c179d517ffd10fc2ca11040a0408b024c11fcde49c262a1e133ae47fc8703cc752cde4afd73f8e479898d784ca28c3190f30feaf1b641462973027b980730b02818629b8ba8bb0b190fcbd545e805e9aeb3816726b389f7175b8518b0eb385672622c352c3602e2c9d37178d7ffa30fe1dca5e1df009891d8ee0131af9bcc66c331794bda5e4973979a7c496c77001000949608f405885d4e634f92ccee40220121c3926a807605e792c7a462ffc097047c0e2e98e15180e779d8548da718c2539cdb21236361239f3adc48b8c235b890d3a72b54ea804ab033d817e3bfd9e1fe86373213b1881dd9e6af48ffe444fb701008a6244f9d44a3e677259bc89f2e422113faa0670185353a3102f66baffb6bc2299c2ebe63009d878c10a680a6240609a865d04b308a6c404ee623eec8c6b19ae34adb01866a69ae235ddf0f52298198173d1eac5485921ffefd00a37792e675c47fd06b01867f4c7f55c9f23be0795c23eae741047d7c12209283ba62ba1c23e2e67a140316d9f353168c15861a34cbc8fb0bfc4290bece29734482543cd013415cc05e1f70b9d1274afab0d7d5845eead1834619d09a230b4a29919017b7c033dbbfd9e1fe86373213b19de6216f9f4a833cfc87cf6e02011023c033c0f9e74c0a6ae0773f9b2cde3e797211089fd60c29a9e1ac17090f2c5481f332d24a5fafc504311f88046f71847f623d824a814911ec4f828023989a5034e08f721ec16223c899f84a61602f21f9a2749387bfd0a31990629ddd2048ed91db071511048c5b1992e5103163c169f88f759127da16918b233392e9e6170cf2526e56ff20fc43bc081e8c68cba0239406a9485014768888d7a3c8888d013432304d9b1d41691cd2234eb32204d60b2821e188173916feba183f10ef0207a31f1323ae002ae8b82e7d0888d7a4c8488d32061ee2e8ac7b84097911a74ffc8b230b2a29d1741780440781f0413a98110780559715659d2727911dff10fd8a089e21d9bdc876d454f022ac518251892c0c0314230fee281fca913fac8c614535362782e2adff477c2a004a3f00ecde43731c40b122c512241e92408bf225c8913fa4926145352e2282eca1a5ad2223a5d)) (s 5 10 12 0x399c03885a6018ae18a129c41104c2)) (d 110 (d 141 (woV 0xc9554d309b42ca27548960b1e9ffc26008f07947fca207a165f9842723e278fe306321fb58987ec8471044cfa44c1fb48ade16545322882f22637f78da19cff8c4dd1c1e2744eb04acca236ef401790c8e0c4e818cee263d798bb8d1dc63711cc4dcfe811207bb97911b26236fbc4c497924bc85e59238319836cbc8abcc70f58a21248170951a97fba16fc240c2038e05b7048052e7850d321618b4481b1e62ce48a992fb7070aa43902a484a05e956a841677f9e702ffb7fc1938910ab1b50251110051eb4d943f62c0ac0b273628d631e40628c060220b9f6a536626ceb5b078a3089d98cefbaceff3ce05ff6ff83271221c236a04a22200a36a9b287e272872092158164f9ac63c80c57c1885a59f6a536626ceb5b078af88cf98d2f7aec23fa7e7fecb6310711ce3c51001e29983aac4582472de628aacb32e2ac77ba60ce4a09f9f662fcc5279c20a287c5905efc3bf0bff593120380c8f0fc440021b4990039df138870100d93cd5181966023c8b4be408e4689f83f66a7fe6233cc5e79c5c5ff2bb818dcc67633bcd5e91f982c247d175a488f9d0c1a4d242eabcd4e47c1759fa131e909ec4f6dc5fe0bb22a9420f214feea822e92e475c0b3fce306c625eda240ccb53ba87a1c07880b11ba1d9fc321cc5325c89ff07858c3d7fc013e8a74a70022760624a48e7f62030e96c6061c198569ef3af03ac1b3d1bd43e3a5e81ea2f0813ecfcf0c38e8a706c05c842434464528834f85fc020181e2b83a22f804a5f94aba498fa0205214fe11e11e420146219437085692151788451841518e8ac0bcea6d0b3ca47f822bb44406018914c0ca0a210092132a2fa0fccbe0e1f0a4f0d716765314f648a550aa4b33f2189eefa28a8486d1bffbd08c2518c6301ce231d5b2047b030202bd0546dbf3adfd5fc24a8a4c3b05e75309e3d2582c5fe0be446cc66c4ef25f13c3191138c11196b5b6b460d363fcadecc970ec5a620baf0223ff0a7f63207b9146337c1d214411ecee97df404df074401077b048f191c31e9d0b15eea520497ce8ba4f0d0ee9766186353c3302e2a22123d) (woV 0x53358654617f7fbfcad495a005fde815194a50c041e040a9f2bdc3058c0a9f0094282a49d593a2a50f4a069428153f45290623fc9d08294f7f11522981c01716421f675228fff449fcf030b10b13033037f133935170b726113f3b700a11f1058e02583505d44c03497c41101017c57d811fcf1340b7f0d2177f0460e41a211d41779659161a310dff6f057d97013dc00086f4f1c8064d604f7a84e89bc33a39d10b58e2f176876cdda02f117ace8aeb045723c11470eed2ed98824d4d0da0b8b0653a9108fff449fa7818588589819818823f6f133935170b72611a13b700a11f1058e02583505d44c03497c41101017c57d0e268167f0d2173f8230720d508ee0bc21f5e425863610eb2298518933fd353106eec52605378a6f9126024ca4b9801c0cbc2b0e916f8f0e80cf04b7866f8c9ea1a52df37da5e16f08fddfc4168a586705e74adff458fc2e4e44185e00222a982630620add1115c998163d7d1f9df01e27c40ed83a2feb5766758701d13a54c6f269f8e11c81c7363e3682e12231227)) (woV 0x11a1935a8d3bfdbc33f99d27ce802774f150133691fc796e9378c38ee9860218eeb1ed00145b6c24743b4a37a2382397c261c3da102d361c835363582f3a916917fa8e23fc88040e230388ce20138048603d185487c47288640083ee51ad0aa642083ee42590953020f50ee64659918505d3c174305d30348bc8548814f3fcc8ccf89b514d9180b8abfd460f7037c541011dd4711de303058103288c103201bcc1033c05ee78008f041d0141815797910e78a2bf869514d0c00b84d18abfdfd549eaa156570c30d238a88582be042c12160c3310b061517097f84b4c518234d1834c74d0e1a8487fe110f761d18a34c3506a706d05e7522d22ff51c47f910081c4607119c40270090c07a30a90f88e510c80107dca35a1e2384107dc84b212a6041ea1dcc8cb3230a0ba782e860ba60691790a91029e7f99199f136a29b2301737ffd47dbdd8f086c12cce1b1c0e389e37d8d1788231c5e245c408822f191c47d67004e709c21380302efe913c81629f0f5231819c1709619851966ff6f10f39b355b10644acd0059b9f8ee27d80767568ff2329a526919a5134108b1d78363d5d600a1d6aca7ead46451910644be108387bac8175ec4146a707e05c24a6910c956513a1647fe89fcfee808fc0303e0dc9781a28e00cfe4cd3b294122a4878841099b3c73349ac0711a3340384712f38e4f2682d2f1cce694d18d50bebff46ff3fba20c0f83725e068c19fc99ef6528245490f1082099b3c733480b381c468cd00e11c4bcc1af4f2682d2f1cce694d18cf078486ce897fd157c5cb311051330c4104b95c2248ea6cdb3264f330c8f057b7d25dc30c6c4c4305c267420bfea37dc2b884b7008413fd236916199061988e1087e36a16817ee34dd292151f59841110611902214207130ffff449fdf83c7913af9c0ee4277f639c9cc8e0a71f3a29c7ce49f129883c7b75a3bbc01c00e60f3fc7757ffa7b1d0ee82303b894dbc1c40e671d987a4d100fc0bb7fd1de7fb102b8c07f21b90a31448c48624189888e50100983bc7ec9e44123d2624f88a5bb2cda1644d69e348bfd0e23fe8402071181c4671009c024301e8c2a42e2384c5f7d04320041f728d6855321041f7212c84a98107a87632330c8c282e9e0ba182e981a45e42a440a7b4c8cdf89b514e1220bc26082ee83d016ffce9a45fea388ff22010388c0e2338804e012180f461521f11ca2190020fb946b43c470820fb90964254c083d43b1919864614174f05d0c174c0d22f21522053da6466fc4da8a6c8b05d967455ff5183e2105e808a851c6503153829c7c7826df36f89bc7be33160890121c7c157c8f90451f08688942061c845302f02eca2239)))))) h (by decide +kernel)
private def wkD:=tree85 d (rL8 [zqo,zG6,zBj,zAn,zHB,zow,zuA,zqd,wwK,qeP,wyC,zzC,zhs,zlr,zjH,zmj,zjp,zhv,zx2,zqJ,zfs,zjI,zi9,zst,zdD,zHI,zpM,zve,wz5,zwn,zDz,qdZ,zbr,zcw,zm1,ztS] zqo).get (rL8 [((fun t=>jU (t%268435456) (t >>> 28))),(s 7 14 7),(s 6 13 6),(uMo),(uBM),(uNC),(s 6 13 5),(uXo),(uKY),(uB5),(uaZ),(uFF),(uRg),(uLy),(uGi),(uJQ),(uOc),(uE),(uAM),(s 6 13 7),(uFm),(uBC),(uFE),(uGb),(uJP),(s 6 12 7),(uRC),(uGK),(uXm),(s 7 16 5),(uPF),(uDV),(uXM),(uLs),(uRR),(uUE),(uCa),(uB2),(uMh),(uYH),(uAH),(uNV),(uAT),(uH3),(uUV),(uQ6),(uCf),(uR0),(uBl),(uH8),(uT6),(uW4),(uBR),(uNT),(uWN),(uIx),(uAy),(uBD),(uXl),(uI3),(uWw),(uaX),(uHz),(uLr),(uIz),(uHE),(uSo),(uCv),(uXk),(uO7),(uXq),(uG3),(uWc),(s 7 13 3),(uQp),(s 7 14 5),(uRx),(uO0),(s 6 12 5),(uPd)] ((fun t=>jU (t%268435456) (t >>> 28)))).get ((fun t=>jU (t%268435456) (t >>> 28))) 8 6 7
private theorem uCov {c:Context} (h:known c (follow (follow (follow u00.get 140 false) 23 false) 105 true)) : False :=
 Gap74.udq (d 6 (wkD 0x8d368654666ff9fd9b625099b0cdd88320ac00719dcd04a4653494d1290ffb72c345fc3489419e54944ff0d25e7960f51b1516c07a209a7420927fe89f7e9e3393c6710493f022405987e604fbd0ed63b64749e94aa7c09f225240e88daa0e8d36870fd0233fa52a9f14fa29f0fc6d61151a9b1d0075f4f14c2c3bffc4bfeae7ebc067e20efe868fe249fe6b46ca25e650e7cc89607807860f3c73247b1e24812f8427e13cffcc4964784784f8f60e41a9d1bc079dff85efeae7ebe667e209df4347f124ff35a36512f32873f944b03c03c303cf1f229651ec789202f70531e13cfff24964784784f8f60f41a9e1cc077ffc27fab9d7667103fd08fda4fdacd925b259f5060603181bc751ec769013c117c1cffd531189ef60c29a9c160070d252d9d5e3f0037e8323e47a4784178b0f30f18191bbe65e93e56606643e41ec78f28f71f2cf01b19b38f1ef1071d14c0b203969490d19ffb0181fac4c2db0707d0ff5c244ac282001e18329d0997c20124ffa89f7f233a4674022202c61f8c09f750ecb1d991d4a5254f809f1129103a11b4a0e869b30249f21f90237a5254f853e853e38da6115021b1d007534f0583bffa25ffa3f2f00cfce1a7894f9968cca22f31438f9889603c01e0c1e7873123dc0efe6244097c109f827bf9849623c11e263cc1c8043a3780f3bfe85eff47e5f319f9c34f129f32d199445e62871fc912c07803c181e787c852c51ee04ef9891017b814c7827bfe449623c11e263cc1e8043c3980e1adffe8e7e9e0d4e1832e667267cd0bb3f63e4f30808be3083c8f2d41bf3cc79a934167f30971ec1a7352e2a00e4a2ffea33f9349a0cc63033d80bdad2e5c0611c8686282fe4ca6e72e30cc184042a2080e1242ffd4140f06b3e18039fbc3612256120f00e321d98412512c4e33ff26bf09d49fed3b6b0100199b1fcfb0f10d7b9e460b67305a6a3095a8b50aa41af676c97305d3c261543f8536a7d01100e03e403c0f40806e6e351bff5cd1f8191c478186cae5723ccbe17dc402fcb8208f333cd0278b0d962632b8dda6979a9c27ab18a217ffeb9dfc0c8e5f030195cae47997cbee205f970411e66798dc89e2c365898cae3769a5e6a727ab189e13ffb5c77f01a0be0300c5715d13597cfa02fa5c0e44d93213c201817a318ae89a5f353c9e5018960f8c900108701e9f9c04003d0280b8acaa589c67fe035e53a924da76d6020033363f9f61eb3c898ece4c79088e7cfed92e4c761af8784c187352a2880f3a9e4f84000807812e01102300801ca81903e919ff33ff3121df2cc9ecc33af70184491a2875fc1438efa42c768b71df8742c16735242280e221a120a024f) (d 145 (d 83 (wkD 0x984686508456e4ea79489636a8d2ff7f4aa600f9250966c4c990135a47a246d0da0d2bac42acb08f8bf0fe6fc0fa5d6a9d60ff43bf2fe6298de8338c7fa4451fd92e824f48a25de04d923fa31de22deb6316e11dd7c9762ac4ba893cc2010ee1024f97654e4ba64fe1e120876320cfff5fb8bfe86aa0390c0e752bcc8e2d95b2c8a4f735c7ee07fc1c521f3781d2f34fb8be8778943e6278be7a1a12724336356e0c876512a8f492753c820fd295916c4bc083168f912c0b0948f22bbb391996d888f62392d1869993f2420378f99698922bd2258f95c5ff06f9188c661302458da647995c4fc27a9989fa8a2bea2fc9f337cd2f4323e7fe62409e3fc7150bf81b881c0400c98012d445737131f60ac6a9f4c6c5bc9e7fc60e345302080e621a130451588b612f01030b43e225809ad12a15b0aca865b3145a096460d199c5729fcc5a3082231a1280778ac46f09780804a0012f84806644b013522546f63790dccdf82b82f9fa6422b955fe3082231913407e88c70b7c081e84b71c08b7020ffc28c74284c7218c44131cc498ea087b28c8bc2ef092a31612c07051595519ff7450e45868e0d839d1ba817805c2a1f5019960042793feb78730fc2084c2468a584401e74d47a4ffd15f965222363f1104f679402bd07052301a726c48b6c8205e942009a0bf2b7453a9418590d4e8a0039184ffa8b7a4440de220c46c034420827e389633c6023c0f183798911405793414385ae6342d6bda2d8c2ca8a705801e789ff42df58904119c4104fc721a240ce4401e7b88e5898e13aecd712c02835300c73b7e16545322680e1a33ffa38fc768245d8fc48833edec4f8b053c611cc283421a3f62aed988f725c174d71c73fb14bb153ae2ba62b88e5a0a023f) (d 155 (d 141 (d 25 (d 152 zqo (d 122 (d 107 (wkD 0xb26546263ff3f8ec62f50dd5a930dc0131f6f45d81424410db622c8f954e47f2f93c4828ed04811214091f7f248fe048f948c0091f317a1e3b31151a9a1d007944a9b84f28e04ac3d28a204fd2564f8a1e4fa68409e3e4103f4232bbf097a44ca965166a62190f3a4e0dffd20fbc60ecc3be048bb676024eec520b63202b8c251194d24c55da311623dc8c19845ebbdcec51d9fcc30b03f9bffd20fde383b9877e04c5dd9dc04ceec6906d2a8be72a0f84029424c6aee8c62c63de4946308bebbee7634773fa511898c43b84828aa4cca5528a3087ff3f8cc72b376c50f5464d0f087d81d01dc02946549ef2a06ac6511cacf27837132798e1aa3ddb4393c5b8987a8d4b8c203938c5d885c2448509f71b13669a491021bc678896506b3c3ac506a244bb8940642bcf8cff58be1c24a28705301e754ff45bdcd429e1774a5896c56211d2c1c14a828e48828a1000082657053ee51bafa50147f8880616534382a80e5a2a2ed3e2795cad7ca6122468fab03a5c606136221300e921d) (d 181 zqJ (d 151 (uE 0x9c8e817870) (d 22 (wkD 0x4aa092cb17fc0ee46a38b1b448f3508fc63f0908f841b361062426694fcd066f104ec6e1b039dd253312cb76e4a0d1cc1ff04285fc0d7442f81b5d3e5fa1fd97e9e24147d9ee47a6c0a6b4829914e1c9e965a3cb5174be8c542bc55233ff099024e046c5a7e55549a0fca0391e4b998b23d05c5e3ebcaf13d24e106c29f9720bb82d6c34e4a605601e5991bfc0b64aa4eb2b507e10da90ee01fac865b96196080a62309bc23b4b8cac5b193f888a62494edc9d4f27c400101e01c050035c07c7540b93e7fc1ffa715dc8eba98e03ade5f1c7e53a24d94e841244a767bc8f678745a0d4da0745d3ba6a6f85d1edf8bcfed16a62f12e1a5a4833ff0261029026169fe515509a1e500708f70b4688e0bcebc2bc9a5210c151f069c05ade1a7452c2880e0a15) (wkD 0x209286e53970024c4a01887e85f2f5c65e98cedb830a2e320a848fe465009e8a74390c5b882978837ab9cbe06bc225c0dae3f99dd2c4317dfca8b76a170548a0e090f064f9a9e86438d88cc4d2269fa985149c4d2a9d5228c5ffd5a20b3031f035018e0682f2d8344709803a261c616784ac701e31c67909442cf927f8e23c616645322a80e9cad592c43cfcccb475fd7e3414631f8a029bdd2fda5cada042a229911f6354408f313ac81b3111eea065f202d19008f919ff26170974ff3a5477fdf190ec34238219d80ed00042536403dc98dcadeadf2b78a4dc9480a435247c94d09d66e0373ef9fea461791fd7c25f99685fe0bfe8f108f115229a33ba295048a7292411f9180400865c4b82f01a10ce35e9d31297c6210422571523181171e093e324783f1bfeaeea082ea849910eec17e423c80f2e633916aea161981621be923490a5587ec21d90648b474fe930bc8796ff50ff07ffdfe18571be105bc43726af925033c5f42e008010808f0033c815f27474abb3a662d398333ae2084125d3069914e8ce03aab4ff854ffd24c8530c4ce5338548010a056812124681020422444b55290cb42089e5290250ecb2bfce8153e5aa7ca4529187a514d0d203b284828edc7e035a48e3c06cb8fd343fe848be37a0e79e547fc06680cd9c91622a0a058968193d362cdfca197912f01ae043107e2b0c8838ad18ebff5a800479ce5ac73801d7d069604612f3ae044c09d349672c25940c3c46b781871bc0061c40afd3c38c8a605a01ea52a943706612e00347c44a01d165a5c65a42665a7d1507aff098648fa01288cd3c1c68a584101c417897811b3100125813bcabd0ccfc347e334713ae4e2d4127cb2a3c4e0966cf8787fcc229fe269d272795a965287964b1520fe332e67c8bfee3905a458059639ddbb99cd8038d18538bf9638060060d183f862794b02f57d5903ad083586483f923886086265986a3dfc0142000e1901e3002ac143be3e1bf677bec878c6ff42aa25180ad187ee91a2f9463f640e53489bb180802213731048db45dd028ce604dc8c842104fc5824c6c846901cb7d044ce795bff2bfc838520c8146d8439851d3b93a098e28488892557962809252200c8df24db8ba6502a8450092517be2182ce087c6c01ecc2f57fd3cc9e00b0bf31c009190f1c043314033827ce8c5453ca48c6533d33043dd60f7428c918ca4665347fe74403208ca6932980ca611eeb7e24d45303d00f48a7590f47a8369367fc233e8c691a7485ffebcfa045e8b1742823382c017f260f5c8e3eecbefafa2f7c0e274857f671c9f49402087ae1a57c9a5c73f40a087871c9508f203d7077fc053d84be4e338ba10bf87188f480c0085811747888ee97040dfbc09204ada47a48eb94a60939739944bd27f95412e06239c591d03f87fa3c305788751704e11342458f182046c3c2c01d7fad9f0ccfe017c861b9ae01ba6afa4ff14cb72343327422124620015500bef332db325cffe9830a8a685401ff3faef0fe0013f4de8410c1444c281d01d2ff409793afe1affbfc90c65097c4960a1955f48a0979e272404880d3004bc710011e50007170a030de532ea3c078b1312225301834c8a7c7001d84c57c46b258a91fd7c5e2febe2745f2a246a164a0abc420a7602a7532fb3479dd11c25ec448dac2dce44a6241bebb1f0dfdf33fbdfe0cf22a93619215a33f1c151351cd47340a333dde5bac6dba18731b271ab8e2aa22998667fba46fe61326311ae597a2cbfb3e7e2e0ff67997fa28c68e3220f90b2f928d87850cc6cb57aca2b288597c67e4a4911ffeb9e82d8033fc11ffd2563741bbc29591f833bb6e808d7008d73f23ffc73cff74146a620a35464e80eb24b00880f0427530220980d60a99eaa1a37ff483f1d83120ef8122887e258c19e097cb31756e4c55da631623dca519845e4ecb78fcc29d8a3b3fca26262c98e12656d09de0112cd9304ee4a1df4104f61167e28c421093ce43989d8049e4b0a8fb409d912e2f034cd1f9cc2a97e2a0aa25b))))) (wkD 0x954a27548820b07fec4322ac27f038463d8ce03974318fe612fe278cab3ca3283bf89f8fb7f95bc24a8a584801ffdc889c27c04a03100964604763c9cc50e8b1282004927c75fdcff5140c3b4de58d2b7fafeb1b7f819f95aaacd685b508f80a48ce080d47c12407055fa9f4781e99e3fc131ab715dc39e27a62a07eca122a0a0f))) zqd) (wkD 0x1087d6e0c8592c9d5228de7ff9f8658fde7c432cd1d013689e7c3cfce6d4d10c4a7c00bce73c8e10b1dfbb820cbb3b8126d0ca7804daee53c13692f39ea7770109b5c0cb9fe53c826d7622c35384300e82ea12ff92074a291f7000e06d1e072812206141080f306d04a75489651855ffefeabea5b86abe157e6b7260aa4166660e4793d1b736b7325b92fcd211e4eca690999cba64f33c199c599d0e60e85a67f9a410ccfdbf33c4e4cf33cc4586a708301de57fd7e38dff42d4018b02e604aeec8f246fb5f25e76d4634738263034788257cea84118287769f18455c4733d5126754c6051dd4b68c247fdfd23546c15a248c24738dccbf6acc8e123e8fb43ed07d3fcae63ba4ae0b30d9a0157eecd059840b43d66835a3c2cdc4ae671dcacd20b3763a27ee2f6c4dcccc1785807c4f858c6ae060261c1080e0242da21)) zlr)) (d 152 zqo (d 155 (d 141 (d 149 zG6 (d 25 (d 146 (d 130 (wkD 0x534a275487a0b1ff5f10d15627f0708068a61b227c1c0ea3319fd845ff93ccab6716d1cef4c0c9b1664ffb7c5b7f6164c5317e3c126e0febf643715f0202b00253264570202b43f92f93f18d0c599d9ecd51c14503ce81454cf2dfb33a921798a6dfff5ea8863fc11e2cb9643f0409bc978acdc9159e1e436761e4263f9c782487f24649766649d78789cdbeffb9715382dbc06c16c00d0951a16d80d806cb0278b303ae2c48a3a724e9c9ae39c5800af19a1ff16df935e45822c3802f518cad78ff5f8912c4fc0c10081a8cc89e0603528fe6c22fcc9264b6723c48eaf4202988ff36fc4fe222989cd3cb05946d6ff57b648ed020ef0d680ec03b3041d86b435b539d02923842435348ee3819da7208842caf8fc21339c26f3846434f8427978b9ea70f51a9b1c807a5272b42610299c095e0c6ff0c5ffd05c47b017c003405c003305ce1343c7e404843ee0b81980660a2a36b843c002903610f1c0c4ee1354ac52b585c4cc152827d38146bf1082515110c03daa10186b592bd62affb120e8f07fd7c417c8381640b2631383841cd662158d09504dbe728fc3fbe37a1c37f890048037e5bf23f9efa24df4b89b78af5386ff520290137c1be670e49aa0214074d17f37fa87d747f507fd7de85fa391de07038b9a3f3adc5e117c47c40212becef231fe26641d07c8133f21e3acf79fc8ab0f1959f6fcbea3a37f5f6262045a2726204de4ecacfa8daa332e7e000068c19b1f78927270dd197b2a6664cfe0408479d0ff1b07212a51980749f405fc383c331f5d844de449c24e249bb3e2afb07e45697b02004000cf10400cf0b48701514cab4f8a9f693b1202405983329c60c322a11c0078b4377f0abff5de4310070038e6241d0d2147437ae6732f08cc82a2c7311008898e109fe68a7552bc9ef54fc739108890f0e4229c1a4076b4d2c962bfcc59dee823fe688451d118000001d18118c08551c59d8c86e9709941d4a051c160160288a888dfcecabe2ce85d4f1472582583a2c1ad97d783fe61a0bfb24518420a228c000c2004d3847ad238228c62235416234090064460d5471834bf53fcd120315d8f97f6f6d7c67be8e097b087d121184678884be494023cfc51955e923c9024012f2069804bec00397057030cfe565d5e491260a783d2060d31a9f1cc0728c4090a02187213c7e7e7b882f808180c7e146890fd2ef9621311e495580c06408e5289062bacba7e962b7a51643219e4328960b29a221840709592c418aff6241a3c1febe20bc41853429a618341820ce9a38520921bc3faa723b8dd0fbf26f937c8fe75200741ac11e6f1fe915d4fbf239bc0deb2061c97fbfbb48f1fd7c43c44300c0eb344113c06f1fc61aaa677450e21d425092d74b02e6c23e31d48b53887474012005166175776bc3fed48e5fafb908e48423423c2023bf0fadc4768471ada2595804a1889447035b3f2225c6b6742b2f31556f1e093f99c8f07f8dffd5fba131f849e49b771fe357b15067c827e97af702c058978033e17886fe8e9f9456b6c7f8d0f9c3392f4ee4588b13ceb069cd508f0038b7fa87f83ffeff0653e105bc4198b9c9abe24b9c27d05c03803851c19c40af9051c153b39330b4b303339710e10e48530c2b3bedf1b17d5f6c41cf90cfe0a49e52dce002d6eaf5b1f824b58eb9e05805898e87671696e59e56a3fb753e3a6791611636386389d93198720d4f8e603a6ad3bc58bbd5d7c61c0dc0097e03c06c06c7e1ec863f4f43ffa138bf89bb19aaf85f85f919899a1991ed8a5c80ade7e9ea73345f2cc00c30c1f99b0820d508f803aa8e1d38a949d5e538825ae1b58036be0f481b5036a3f3d2d2d4031a04917d2af3e86dacdd194bf2bc2b197e8c80c8523e926d64e147efa54f2fd4ec8090a988acd4e9060391a10ff1270a767ab85b9154f07c85004e318c7e681ea718d6eed23c65f40012b8df3b9a27a229f87e678cfe814262c2beff1270a767ab85b92abc3e45009c44d67ed07a9cc6b765b4723afc00245d7f3bb45e9143f83fb391dfe044362c2aeb2c8dfe05b02f828140a651b2b387e10da90ee035b0d772c35c4044d0612595c23b4b8d6c43193fa0a262924eaffafbb1aff80c7956b4cd58575c20258285352a7704cfd13a08024c218537851a6b70c7c38421262829eea122b286e479e2b11bc25e020128004b612019989a912a35b1ac86a66fc15c17cfd3202580ae557f8c2088c644d01c58ae22dc25f0181c07045b1f8c664226a1ed87b2f0cb739a2e825cd6a25c06b9aaf58c24a8c604d01e0c6896235847c02010162882e3097a94aaa418ea05042135e7504b369c618808e015a557b4610546362800fa2588d611f008220d0a20b8c257252a33a0c6670c842135e7504b369c618808e015a557b4610546362880e2a4f) (d 83 (wkD 0x20d284e4646f8d3c0a2110a0c98ab384023ba3f8ec189be67a5033fc970acd332c45034c0a2fba9fae5598498d8d8aa03c646f8d3c0a2110a0c98ab384023ba3f96c289be67a5033fc970a4d332c45034c0a2fba9fae5598498d8d8aa038aca1e9d918f16bc122211218992b180b51f8e148fe788e4188e263cce22c8e3fd46023dc66789205ac121f8e74a7f1908f6146363c3200e4746f8d3c1444450c995660348fc6191fce811189be6714c8e3faa80aeea6b1281a60a278c729fd48576125363a2d80e2a0b) (d 148 zow (d 158 (uAy 0x84c105dd07a) (d 131 (wkD 0xb5520592c093517d4617ff56882cc0c7c0d49a0bcb60d12425010f94f1859e1233d078cf19e20c712550afe4b0f29e30b3229915007a53d0be0176fc247feb6a23804a40440110729303a1b121e06ab0ac42ae0c13a40ea286218a33a85d6322884435d808a25815a05b1308a222ad8ac3aa43d208807c01ed15aaf592c54e12cd3fbdaa47cf10efebe43e1d09612cc099d03a6f4a1bc8991514ac58eeb124297c91f2848e43ded123e97b8964d8f684b4bef5f90f67da4f1ca1f1e6ccffec65f59c63c2fff0ebe0360363f5f05f1fa3a8685891fa39b0bcee18830b78b18fb90baec798cbcb180bac9b3c0d94c1898c0da5ec4eeca0ca42eb91e67197a78620d5311803b0eb137fe10ff9c89c203027fef9c41bf893a49c04e4fd0052ee6a0910843e60619560d0468236fe738dacad6174004327c006b28dff922bff3b1ac4e82c3186a1151106038c97a3e9ec1faf9403fa2002d1f904a70205b8a5882d52e00f06291033ff2484de129fd30910bdbae5647c23e10980a80c101c81d61b050830a07c071e08f63d195c7f0e0a292632000aa4743beab1c8200bcb142aa90c40a9d28012a1c4d1089f6163f53fa9318a907d1ae224fe2e063f85bfdfe181702e364212710dc58077024d6a08a105f8836c5910455ca0db008212f05ceba2948e42d3b0363aeb786191508e203d6209dec2286fe17feac8202011c4d0894be468104610291096c7410460213180e932555bf096ca4851114f8ae038d912e5d5dff7c68305028fc603561fcdfde8d0891808e225320add48e0288091a1fd63316a25bc2977f430ad03a7156f4f4747fed094febf1b49480201285170471ca4252a15d4175a16af4298d3f16150a669e5c00a3a02c380a669ec33a0cca3d88863172fc2caef627b305338f2e14e983926a8c8c01d71ccecb867fcaffd5df131e1304c3e3cc713703f3d5d390a41df23af2898bdf0f06411f0995e0b97c27081743cde1a99313be660d3e4e43c34e4a8c7701ec962b31bfeee6feee78d24fa40d5a45d60b3a491e5548c29c4241e6875cd421c0e890066927c2ce86671d333fa44198b0ffc2dbc6fd9cfebea44322ac45b0202880214791d5b90d9ecc90469c3c08913f28497b33913979894fbda2e16eb60f08c2702b71f67503fc38ab81011c880ad91e52f2682470234647b3f123a1fa7063963aa1011d050feccfe4e5a62bbdeb3026627dbd3f87fefe2040466209c88aa411e4ef2a860bc5818f91ed41baf25454fca2a5ecfeac25bce2786789edf7f0e40808652644809708fc77738660e560238f24944f48e9f82734e005d1c00410ea3212e46feec0e435443080ecdc45f6f5fc3fefe20404b622d04793baa9185e2cac45ad42f226a066a4f127ca2a5ecfeac253bec217f53f83ffa32080804310d844d0897394c60bc2c5e8b282f27131192a9921a5f67fb0846144453a2900e7c68268a1e6160c8439f86e0a216140f00e4e371fe022bc06478b88d888162c171fbb8b3200c26114bcf407289e24080457b0e91947b39947c4f04f4d3c6391058b1917f9947d3a78a7a61e9353a3c80e4e371fe022bc06478b88d888162c171fbb8b3200c26114f8e58382115ec3a4651ece651f27a09e1f8e44162c645fe651f1f3d09e8cf4a7a61e935383b80e63fafd233ff00db045f0493c90c50f0d8c5495424b836ebece8fdf09dfa3c1f33d822ecf2a7df374fe793e62bbae9fd7e9236c63e091108907cc90250f0c4c5495424b9b6cf391d0f4783e67a92063b3cabf9cfe793e628b9eba9a3f) (wkD 0x5187ffcaebc8117049f87ea34824f0fc3fa370ee02c05b7352e4b849eb74c26c1b99b04c298130ffcd3f364dcc34e6c685e01de82c4e2f8ffe13f47f11020236311f481fca91767924308620bc8f684008d0374a847f969154bd9fd584a79e27f690f88f01511180d47ec020db3b2263ef11ea131744027d9820a7a7f244c3d8fe7fe15fde403e493c8827b21cc9d526767a48c0bdb23b2381382200980224097eb015d3815802377044c2c66a7c5a01d7c2ca45aab564b159adffc5bfe3a18898802c53a168018452080510e2837601c2e426ab3a06a4280343288fa90c029a63553ca08d0c598de162f89fece9fd7e921b64957cc90251f098c5494673092e36d9dd238bf4783e67b11767957ee9fcf27cc528bed94ab85bae43cf273afc3239fe1c57c4ae44056c7f2af43178b0f1d275b52787147aa01204bcb293ec2c7f67fa253141bf81316817b7a7e1ff572800005a2052423c4b93020b8a58435505c834893e909bc253fa60919a9e13007444325c7e68f970d7f25fefc7852148f8f2544da8fcf534213a1403be4758d3a17be2e11f1d10cb85cca0983e502e870ca1135e6ec44ef9fca1b0c392a41ec07732473fa3830ff127fd5c10bc2f03a03a1f978b1a720fea41154ea82222167c6b902db476a08fe835f07631e08e2d68d608e878514540937baa023f7f6b60e41aa220c07b45c2dc461e0ae0c664dfb39182dfe1fff7f1b00600633f011009bc8d891a5011e2d2e5662a21978cb2c923d3a865ebfc9d90c93ebe8a68220226620623fa73fbb110986a0d5190403c0ac919d815d074fb385c203f8c3fefe3d0268134ce600b0e988f450a9251fcd54e2b04d105403178c59040b41d5b9a862f01d1e793211788f9a88ad17280b00599ee67f641014c3926a948f01d659b88bedebf87fdfc408096c45a07ea06a7230bc59588b5a85e44d40cd49e23f513454bd9fd584c5bf10bf0c8e9fc3ff7f102025b1115481fa81a9c8c178b2f23da82f4e4e8e8f513454bd9fdd84979ccc4fb7a7f0ffdfc40808cc4139115481fcabd0c178b031f23da8375e4a8a8f9654bd9fd582886a6c5001d38aa2723c0fe25ff57cc811f3aaa67a8aa808f82c095024ebe4308fc011e81035195e30047c469a220609bc093a78d4fa14a61a635383400e9b1a27ff0aff512944354cc3104fb1c0e23a6558933c049794c523a24707fa0c0730d3e9aff7094ee190e62944f1235)))))) (wkD 0x8229a8d7fdbc3995a84d617580000a22482812e10ebce4b0b9ad3f0538433743acae6145352c2280f289d0b0243d148ec6f8105053b23702d047931104b9db3c98a2fa309354fca0a5e4ce2465262125effe8cf91218e1678204c26782166082f4e91f06c538c76223f4ca831d4c024b9a7f0854bf4ce529904f62a4df3ffd15fe2328621c038071f87104fe2330a86ceba9eb99cb91ef80412608402907008210021fcdafef8473b9324262ecce5a2adc96092b17f831911123024b16923c95e5a490c878437d843083cc94cdf297109139f43917988efbc7a507150bf81b84f800310c8400c91380309c457371319be0ac569f4c095c55fc60e346322280e2a400c0623f1e0500132094bf288f28ac45b09780828061d0f889602612c4a950a02196f2d04b24078d0e2b94fe82f1841118d09203a8ac45b09780828141d0f8896026b44a950a02196f2d04b24078d0e2b94fe82f1841118d090038aa9a8c5ff378732b509ac2eb00001444905028e14d2c2e6b27e05b87343acae614536282080f289d0b117fd13fe292da1dc0483606c67c8e8091045e2630a894e78824bed339d2383368781f31e9f4abf3a7f1e47cc5811c63ff46df94901b6490d83637cc91063e4c62a4a606d9092e06db3ba47075d1e0f99e9f957ee9fcf27cc34c6a645a01cb455b94896092b17f83191112301fb16923c95e5a490f5ad7dad083cc94cdf297b323c391798827f9ff0a2b0bfc0b6225f1880cb68952994443565a32e480f1a27f2b793e1e82f187f2ba0380cc05d01527cb3e5717fc1be46090994c091636691e657f91fe0f313f51457d45f93e66f9a5e8647cffcc4713db4ffa47703130b69ff0038368bfae0dc8e322f)) zqd)) (wkD 0x298653a5f4f2490845a30897fefd12e2e4ea04ea4897112f0f4eaa03282429173800b87ab848e9cabe7342f39a227514ea89d587a75413a92d5c2a673433ab434eaa9d587893494c8f80399ffc407d5cc0380707b0cc19c715e204075953ac387886c6805706cc4022429c021b8024249819f4fbc670d8767f8097702400218d33fc21168c24ffabb2d126a4c026124c24e699308890401669723d657eb62fad88982990999a64098974ba9d6c33343a64a6661c935323180ef4707ff117ff5736e0f541ea9dc0336e6720e3a1cc117fc9655538e872686254c41c671eac8059a8c2b83d5e14610e316a28f5407188e360707ee871f9e9fe20f9fd4625dea888341159aa12540716520c9fc24fff9a80b405a3ae19a9c1c80a17f00ca6b547e35b06d8afc7404572836f0a023691b52ba77f08c916df402577b69839008746a01e01509c1f4134ea80f9dffe50fde2fb61803a207f01303542440a2c2201c3494248610fabe6e0ca8ce8ff5709af8e8abb40ed13a21d19f6a40c18427ca11c44df02ac051df0f27bb43da8076bbed41da2054ffca2dc3b5e1fb520ed761ea35323780f3a8fff449fc1740314929302c3034592b899c9a1388fa1f88f90788f93c612ad860de7e326608fd3c4d4e30cf0e41a99178072d21195188ffabf2918b2598520e146008f60a74410c9811c2a67323e60ca1e927b82f87e6f838999bf05b839e1df2fcc30c6a705f01e74dffe8e7f1740c792039c68618837ea92ba66073c1dbf67c5f07da04045efe1021e879be2073b7a6a7805f439ec1a6353a3080e5a424a2d)) zlr)))) h (by decide +kernel)
private theorem uCow {c:Context} (h:known c (follow (follow u00.get 140 false) 23 true)) : False :=
 Gap74.udq (uG 0x6b84950d257) h (by decide +kernel)
private theorem uCox {c:Context} (h:known c (follow (follow u00.get 140 true) 154 false)) : False :=
 Gap74.udq (uBl 0x28c4090a) h (by decide +kernel)
private theorem uCoy {c:Context} (h:known c (follow (follow (follow (follow u00.get 140 true) 154 true) 25 false) 23 false)) : False :=
 Gap74.udq (uAR 0x308872a617) h (by decide +kernel)
private def wfI:=tree85 d (rL8 [zow,zBj,zqo,zAn,znp,zzC,zHI,zdO,zs2,zwn,zkE,zit,wwK,zfs,zdD,zum,zi9,zjI,zdP,zaC,ztJ] zow).get (rL8 [(uO),((fun t=>jU (t%268435456) (t >>> 28))),(uUT),(uNF),(uXQ),(uCE),(uRt),(uXp),(uBN),(s 7 16 5),(uLW),(uW5),(uGn),(uEQ),(uSo),(uB8),(uEc),(uNa),(uFn),(uEd),(uXa),(uBG),(uYP),(uGK),(uFQ),(uLy),(uPJ),(uFt),(uUJ),(uT1),(uZA),(uCh)] (uO)).get (uO) 8 5 5
private theorem uCoz {c:Context} (h:known c (follow (follow (follow (follow (follow u00.get 140 true) 154 true) 25 false) 23 true) 146 false)) : False :=
 Gap74.udq (d 24 (uO 0x838) (d 83 (wfI 0x2511e8d216e299851275487a418ed1a99ff57166617bf81de0bdcaf7897b00d437bc07780299f81980175356c1d48d28c436356310c17b99ab40a681a94e1a87f10d8d5b5c352fc4566a6c770fe1c3870ed349072ce0244395344e6085d22712639c6794915283bcdd212e9daf257f093229712c3e58fe77fd3df0d87a845c1e0f146a7d8367622e6c987eb0bc8d78ba3f9d1e2cd508f9b3c556d508ba3cbc45e99e28f6abe2f939fdaff083c20a241b3220197dcaf84055c58461e94abfed07c2858205b7918094180e7fa7785cff184881478581e263485e930831d6c4ea91463fff5794c21f81cc08799c091021e07003ff0b23cec215867a4e078967393c9294cf08c2448fc077e9dae4a7e130e31a9c1883fff0ffd5e541d670248752c8f3b085619e9381e259ce4f24a52390f708c2449de76b929f84c4a1f3254889a31ff703e4c102c103eef86096e8d84895850441f3a6c4c2782dff86dfd9e8454382022220b7b3d100ea34e093156223c7eed5014f239f23a02a26fa221cb68180f2e817e2b8b8d127fca1fc0100f8e4626062e48a0a7e2e12256181307850233) (d 16 (d 122 (d 152 zqo (d 22 (wfI 0x23d56a953a511a420c9d3527948964f94f9de3cf3fe8e3e1cc39572c9c521f4b8c1ccec9e3e62e930f7d899ec5cca44e464fcc7d58f1b27e53a7c1f51ecffe6964fc8f3e813bc73ab86a494f8f61e2ff5f737fa67850c594839050b3be8b943e226917219ac215c7d62fb8e16061e8493feabac205cfce961e2aabf80284001c0a83ed80558289e3671fc9ef91e6f0184c44d9140b126c06774d0355d3358c8f40c1d1148b2d5854482b323416bf2c8e5916229961a9fd2294c62470a2747f2ede102d8b6a1496c276135617570c172056a5510cda13198116919946ca1d23aa941f410df8cea1e10325442e8781a3713fd5e29a3890492524c89213890e26c0dcc209e9954a269253ef84d9f812429263f67e4f24897d32a79260cfc09204935b882cd4c0d61e3c6e39dff00508ec68434a0682072da0102a840414804e1f28134ea78cfbdffc43fd8e82d9190b771e0ad3e384f479e0bcfef93b24651c0600c47631db38a32eebbcfc78ab286076faf9c3393b34611c8610c67666187344a3c078d0bfcbd3c1034c69ca4d304ecc293d83ad19d60f27fc176ca54698198199391f71e546c49cca89a93f8f521ea0d38337ee1e124254834078172d6511a42dc52269d4f28c7fdd83eab22c81f9f23c25619897bb8de122251c1407effe21fec7416c8c858ef338f0564f8e13c8f3c178fef93b24651c0600c47631d198e714643cde3c5594303b7bbbb34611c8610c438d47e34a9eb797c181971974a8cb833b995dc1af466bc1d63ce1ff04ddca4a2ce05d02e93c95a46c6467131b59be43d20b3c19c212049f85149510da1e0634c650d89d521a92c13e35ff22df0566b6255d06a2b60567fdb53336b28b14b38b21f627221ea3529f621eab9a9259ff6d2e43d66a13eb7178dd68fd7e9ef00cda426c0007784fa4449b22ca21905cc2448f4164749789786811db8825e942910243) (wfI 0x8d31134a1b13aa4350252ca319ffab8c47e052ac080823c0a0067eb40f29471134ad4aca815c6348c230a0492016e1a17ade80023c40bf434861514f0c01e46fdfc3cffbfc24d6220960284950464ef0f48fbc21e707103a5d440e61c0baaba4e4a61720882c433e50747dd4ab030e4229b1903e9506929cad592ccffda01fdd224a00380125003d623c12626d6d084bd37e10345281a07d706ff00be610e140ffeec82621083c810e250a152295d4c22158c209317c40122daa54f61902d81057c408402888a805d0f3d1e8b4683f8ffaf05ad3a4a1e99a91f8a4f0522135cd0f57c2044a58340fbfe2e057fc27ffabc8398b10ee9d0b85710616c6185f3fe26c458af0200408da8b1810e378808f79d4f6c6582f1202410f0d322a01a43efdba1fe3ffeaee2631b5a19dccaee8e661e72f1ffa9a5ab860609ccad6804f00676e80773f353987ac5d31310c34a4a7c610f0c24fc9e7237d7cd97d5f720cfc4c6dd8093d26778cafb89bb179e3e09fcbd3b5dc16058033e0b20cf8bc8ed976958bdb1fc6a6bc3dd8ee8b22cb38ce8593869c9529041e5d7fa8dc7081c3e57620e8a570062002ebc43a3816402023c28c513a618a86e9846738de5188b758aeb58c48758e3c184747c624aea05d5820a45383b87c5116fe37ffd5d6686d65991b47e1d64f95ece8ef5638fdf258f25999300982870938e3c8e9f159941d6a23f4fa9f1e6b3326113190ea9330f49a9e1d43e0bd7ebf4f380c88003bc27d2224d9163fe186122320001e50ae88919678978680ca041bab311dddfafd3ce0322000de4113e911e6459342e30c2446742ba224655c8a4bc34066dc406f4a15fc00ffd30d760827857177f86063a9c1f67020c184d2f300077853f946b12401fce1304113110943da4ea25c1243bbceaf7a8ff898fecf5c8e74b943706a41a9839e16abb0e9f3b2ede39ce972b8697297c1b70308c06a396c2fafca20be0752cc7779d5ef507fdac3f61ab9ccad105781db80848084ccd012f6d520b81d3e765dbf33b4082e6f009b858560b51c12f830c68806e0f0231))) (wfI 0x130164a04d1aa33aa44887ff5f1e1febe0f82f0eea3c0386343e07cde7c6c5cbe7d278798f8f6f09626c68b5c120245e9665cb189c783d7473ed6c60c5d1f0248490c2d04a84770f6a558d6faafebf5f3b4782a8c34d1e0d622a8154dfad62891d1a5ad28e8fd86ad62af8044022c5d38471478b5891a45a34735bebb580b466e2011208a1c76c76b7aafcbf5e768e0a8618d1cca80a86fd662811d18b58a38cd6db088f5e010010c5d308c51d1188b464e5a26e0020820870b41b1c1a43c7f5fb397811644210137c95d104ea4b8a424c6605e649088fa46c8e8a4b4795bc9a012c8a9c4bbf321522f87d31f767cd0b1e6cf9f153c79f141cb707c71a58aea2922efc02094a5aaea5922e1f3e7d1536d2c7750917284fe3a0ce8757c3502878700f031e8d316e24e403bdf3a9be104f0ae4bc2e45f83b6f2813350253219f28f01850451a404a3019dd32bae1a9ce498ea1c132099f204d94c90232f262991d060c7e9966a59bd33400cbb7176be749ca4558dbcdd7faf9f0fb1f0ac58a2c74c05192c70ac159bed8d9987b589a3adb5223e4e26bc28d4f80000080d2f0f819a34965e6df9d785189f4008010c75a71b7eaff2f89fbb1f0ac058d1639600d44b1c2b056378dbe667ad2390dba12366ded3a5e06a427e000002065783f062d4a5a5f781a809fa00400870b39b231f03cc9fccffc279ccf80f099226748624ce03ddd3d03d57c30ce7c93c70c3645fc53d34c53c90c899c1a01a09a7834f29eae86ee9e3fec0ede9e68604ce8d08d18d3ee9985a0d141141e568f838147147a1251c1ddceaef035cf13f4e46b838cf9c7fe09bb3a851970c06119f4e674709b1cfce8d76f38f841978c461b19ebe63c28c4890730fb87cbe062544ba004092e0676995ae2f0f9d266f1aa4c261f98bca8904479b50ad01b0c7d35b503d0047db15a7c5bf0605bc5bd022de0ddcd5dc1876e64c3835cf98ff826ed14cac167029814d3a2b99b19f9a35b7a0f982cf067125226fc28a4888690f022694469083275227d2e74f8184c2e22b8380020253819de68337cc92643c38d0a0427ea2643e13168c10e4f9ade870013dff25f31665e0c7690d4ab6b73757f5f5f0fb4785530d25a351e1ac4b46154154df5a36512346ad6a8e8fb0c5dacabe022022365d3264728f2d648d2f35beb6b0afa08a08a18eb1fb6d5fdce3b1c0a0d812c46311620500a2228d8c621216c29066d99289d094da49fe72de126462e27078febec3e5e09624b9092c1026f25682627a5729121e3305eca44473726c8d0ee56e43d011ed841094e8a41e642ae77f81997e401012fc0cef32bdc7f3249ccfe0439a1408b710082510a6219830c7f35bd0e005ba81409e27810e8b70e0634c68cffcf04100fbbe1825ba03b212256120f0783367e134bcc001de14fe51ac49007f384c1044c48270f690e791c88363bbceaf7a8ff339263f8ce8f5c8d35094370654195834e16b0b0e7f3a3aede34ce4730843746dc20280428e5b0518d100d41ed8974a04cb4780ccd1900c367ae5a96a5a96a0fb16b2a116466c4e13a28822e96a68c064f258b37a865819b5680a22816471178607f023fdf673c0f44ae096771aea46cd36e2235679b8a67d6239a45112dc56736c9fb8cb35d3785129cc44c390728e439fe10324443287cd124f)) (wfI 0x9a34c6511e9d351f188710211dff1d660c710c3c70a1381428c40260f9e3d0583fcf5f83014320042578377357726f535147131e2783bb4504538b0b274570223e733630378b6f41f0053cb572b7612524483207831fa7d3c0c688d3400b134c0dda6ad7279a4d4699098f0c136a890465b6a13806a3e0083b4cd863705b7507a00cb5c5229f816a3c24c48946e0f1fe7e7c181ce39d00e139c1bb9abb9f9a48f98f182bda28237dba131fcd91a83b99b181bc5b7a0f8037e59585a71fed8f09292241a03c58fd3f6e0414ac48344da04ef257b411dd284c01e9c2522a87074c5b03171543ca080dc29bf0d40aa9c9ccf6610435482f0790fd3e5de04212e225d919059849760427754988480a6b94293dcf15250420d11591170b22cb25213c2e21d52bdb02f9bd6465c0c8942461210933909d8f5fe342bd1b0dcfcc400737f1d30d760813c15c4bc30bf083dd383e263a023e183605211d3e0f90860a1261c11878b0e7f098f26420604e7c26ef1abee1d9bc65d89e3f18f13f0a1dd0aa23772f8bebf9d08ff9a8441d3267f1a376df40fa80ddebeafb37e3c6def39fc263ce7d0818139f09bbc6afb8766f1976278fc63c4fc287742a88ddcbe2fafe7423fe6a11074c99fc68ddb7d03ea0377afabecdf8f1bbbc88b0b2f83e3efc97827259707ddcf9b0b1f36ad3cfdb8163af6935105c8c1184ded5a6913fa63e9e7cda9b77b1e9a082f462119b18ec68e72cbe0f8f2cba5e09c965c1f773e6c2c7cdab4f3f6e058ebda4d441723046137b569a44fe98fa79f36a6ddec7a6820bd188466c63b1a79c0bd234c6502c1dfe03ca0c63dd3cc14734f3c49c73c76c05ee2a44e8473e1901908a54e82e8677e03cf3d0a5aa46e8077e23c1913f17b5e3cdc7ca58803bf6c93d8209e15c5dfe18bf07d9c47f03011e88f9018cef32bdc09be9893702bdccfe039cd0a62b022e3e1f4a15e633323e063f991d66fa1cc08bafa7c5edf1dfe03c677e20c63dd3cc14734f3c49c73c76c05ee2a44e8473e1901908a54e82e8677e03cf3d0a5aa46e8073e5913f17f5c0ca26146c8ffa9be88c8c9646064718548602c3b2229900adc283a439ea5cf572c8ab3d58105828f1203c5843fc0f62643cef3d829cd2ba762e16c072e52926221f8e80119894ae9849190fc0f27cf6526f4a698087e82333e2de7833ff1fe8881e30006c1fe0b6207a0e865844800ff1d02446e50310f8f37ff65bc100b60b76a1772aed5a1ff011d94a82fb7245033bd2970b67906efc9b56f23d405f5dcb9f066d851090f8b81e2fff93fc03189f90820c37b1352ea24ef8043c53116213f0981311320a52c230c4fc1b4a662da98cb009f94cc14c166043c318789023b)))) h (by decide +kernel)
private def wnX:=tree85 d (rL8 [zqo,zfs,zow,zBj,zAn,zdD,zjI,wxL,zzC,ztj,zk1,wyC,ztP,ztp,zwn,zlr,zut,zit,zi9,zuT,zHI,zum,zpH,ziq,zdO,zdR,zcw,zUe,zcz,zt3,zyl,ztb,zHB,ztS,zpI,zdP,wwK] zqo).get (rL8 [(uA0),((fun t=>jU (t%268435456) (t >>> 28))),(uWc),(uNB),(uPd),(uHa),(uUY),(uR1),(uAK),(uB8),(uCg),(uHE),(ua4),(uUU),(uCa),(uIL),(uKU),(uEo),(uTO),(uKZ),(s 6 12 7),(uUG),(uFu),(uXl),(uBC),(uYG),(uLy),(uUV),(uAp),(uae),(uOR),(uO0),(uYP),(uGe),(uKV),(uAY),(uLi),(uGZ),(s 7 13 3),(uTk),(uGb),(uCf),(uBT)] (uA0)).get (uA0) 8 6 6
private theorem uCo0 {c:Context} (h:known c (follow (follow (follow (follow (follow u00.get 140 true) 154 true) 25 false) 23 true) 146 true)) : False :=
 Gap74.udq (d 149 (uA0 0x13b411251441201890657) (d 141 (d 152 zqo (d 169 zfs (d 105 (d 171 (d 173 (wnX 0x250a67a098589c19102788c7f6f91f827a89c0c244f3be3d83a7851fe3c98e631fbe58128e57a4c22323c4c82645b315e91f662c21c99991e09e87689bd7a6c20323d4c8a64678098fc3ffc44ff97a79c03e07ea1f04d90fcef3f60b9cdc7f3f24f989feede02b394b926c88070b405a17dc52e47fb8a6d480703f7ba5cd360403a5a12d0cf1b31e46e9c1931163c44fedfdfc0f50e63cef3d829cd1fcf24e627eed819b94a4f86f81ef8d01a11295df0ba33df03d0ea4de94df01efad800c8197c398d42f175fcf74f1f5d015c178de0a7c05ca088028b3050a3100b41f461baa60bff5e70a0a5a5c682820b304601b8ac6983812ecb3187fbce9dcc6dd1d8a6b1a700927eea30f5231415c1f2229a24e938322c06393f7ffa41fcee61df8262b512113106fd9f1a020f6495d88fc13f57c921774ce37c6594b336290b19772be353df3481dcff2c9b98d2275ffa37e2cc53808ac7e11b99d28d2fa588aa040a568c91b94c8e92a15d2a74a50ff361143f9d1ca3fe0c7fcb520d0a61b42e63431d914c39c88e54199dbe74e8cc59eab6ccc5a456c567f3a797b42e61a7452c2e03c34b5e9467ec3d79e47fe97517a6148cbe98d23048e612cceb985015d8875c4758faf20a26f4d22d5e67ea17bf630f523951681f22299d4f2586392e9a33fe29c44c44cc9ad898eec6c28448c862c641e24238ed1a94e09ad1ac3c69be168362a2703c944486883ca323ec9fe5ff5709343cb547d023e23cb079760850147547b029151c9347d547b623d2f91f25e3ec48f8b5dcde8f625227f8fb18fb423e4fc7d98830d4d0f20f910ea7066753c2e4fefff11bfdc742b13d30f03422b3beda9f0f03e6d2576d1fcfa9a163a039c5b0389a16da83bf3fdb4046f3e689f0f30e41a9b1a01e221b4ea30a4ee7e27fa787171985f10b49c37c407c4982286194266930db89795666882dc3719b6938ecd2d66959e149d988b118a0c20f4e0ccea447fca1fa901105b532450200f83e2e0e85da843ccbfea27fa2e40c2b8d5186e4c804fd7659cef8872ae49023a451c8504bdd347ea05411d7f7861a645322b03e793f0cfc76afc029f9995f55f903e137904e20fb93ea27927e577889ea13897e86f8e9e39f804e8b5319402c672f13afe1c945323303c44345674dc994f0a74ff33fa09c2c4f3112a9cc5d29b097d0a625f270f84bf6930b47dd4aac7980df37aa4c2088c604f0788a4caeff83f67f164b322aa7623fc99a58fb7938f8f8be931623dde8d68fcde3f32abb258410d8c89c0f2915f1ff067f05979102b4cc08fe24d9a0b15e87cd780711e37f90162387deb1555e2557654b0c39b1614c1e1a1251) (d 19 (wnX 0x9b030f67548963d217eff57ca2c8c5ffa22ea3b3ec8b99c518c2f60264f0d8978c2f22fe225c442ff1017e0c40189080bcfeafb5c311bc80bcfc3127c3d66a6070079422470d7fc8aca4dd32b385989403288f36395400c682cfb0a8054859f4a0150943da4a1194bcb3ee2aca03062114c8be0f15ff8a62821aff8730ab4ab05730b3bf4047d831eb8c18c8091cc408d74f20b395357df9012be09816760c3a29816c1e72426a0d) (d 148 zow (d 83 (wnX 0x828c593effabd958da843045600bf08fc21d7206fcf64727e4855491e10e2abd454150e144352e2503e74f439c67cffdffd20ff3c3d89483ddd3d010790534d3f4f22739f35b29922625302a02a4991073f4748984ad81eff7296f9932632a22a6f7320e41a201d81f05e6cbfea2ebf91f355087dd3e402eb8858e6d49e78f100a8c93454e09604b1005462082f32722684e4c0b2f79f329b4054669a39614b37744208043c3c83c863c129b5a015e2d320cce79bf44e1392102055860420f7a0328cb619e77feecc4a481c70c10c81c03da9cc0849909c44c73c4253b4224c2c6b530d478910921e14746302983e7487ccf87fa7fe8e3f8be81e69609625e41e20d3cce9e9c6abe1fa79139cfb6b91795581c01c26b883a742e0fe01665e89683eb99799c11c09e2e60e41c836463f03c35068c7a53d7fbeace751ecc1b3013467503ace4a28f40e328d445f587887892663d43d063d2ecd63d0b8d278f521a9462e2e83c193a1393e3ff44ff1740cdb06c4b20cee9a4eab95c91f96539165980c0324e3990a0998a059262d9823cfd353ce6598c4313c560c31aa21a81e4282f4a32fe245efbff42168d8f706e46c1bb445d901074b6611172ac2c848bcaf48bd8de628f30bf9dd47de2bc87859918c8b80f9d3b31c7c3f807fe88a7f1a3413d8c2213c4100f33b1e804539074d850fd8f231cf1f30aca9723089a304241094a5c40ecf6cf90e626125f4b99846849212c3980e62388a8d909160f0da3274f7fd5c1f8da130e7709eb22009e3c207db413df4840fe13dbc383023327848cd4c08a0f9d0bd93e73ff4587f34684f661113c4139ecf8f402c390e9e14aec71fd1caf64c22d181780bc2732bd8817bda0d18451b37e3d4f7b36119788bcc73278824d4f8fc0f21064ea912c47fa7938f7fca27c0ece2625c908318980ecff2b50f9c1d5e8a148329381880c488a186f08f80ac82e0834bcad2e8a168333111889e6f61b8ae8a721b367a7b9ecfe24d46703c0a640d22240c0a7774af1a8bf2e9c0178f6c405225184210a101284d70a8b0af7202d1384a127f07e90c44f3fa3c93a8e78fc0b331e91898f02ceeecaf1d4bfd8217c8e62d2328e0d01a218b2afd715464ecc593dda9cc5b466d09a13f89bf21a08e8233) (wnX 0x1e93aa44b15d2f885ff8542728ff33a043106a98a2a250c2b9b043ad2a71d7878eb6fc28a8c4c4307e39a9ff70e1a7f80bac4a4a9c329029a0300523633010ddca42163110044038eb854ddde5786211ca8a20f3921a54b858209fdd1be1ff3e01e83e700f727981469aa27562894034e053040020098a1df1ad8c8dc140c1e94f3148c8dc88ddb146a003e7133f08016505257a221d90e0c9d48996912ca37ee9879ffadbc6137be0b985fd1a8601f8204dee0b98010f3d82738053baac633f58f1f853facfd21fa01f8e03dff4014ef6f1f8004dee2043efa7e8dfb109a914d9060f8330861a812b2588bfb1ee8f1fd3e7113f1168091044ee2ce9a620e5d1284a0213e160582729c2113de8f0a4971812e2cd167f84e0013e96258e753d8693fd60bea067743f83fffc2171960094494ba6549de249566486e261189ea5242b5245bd85c8030a08684e079e8f4bf1bfb1fc08785b07fafdd0647b80c069527cc76a2ddff16e6e2e094e9e1f3f18420779a5f89733b89ec2a1dd745fc07f3f783ef8edf57b888fa189dae033fcc7ef5f82bdb8281480af2e1f3ba6d364f9a5c15e5c944a27dd82ca6a745e07c9f80bf4777f8d3fabf6217f44b3a0127249df12bf680ab23fe4ad274bb040100067a0678b50d054a51748f68ff153da6e8764812059866a6b0618d528f20f4fa219f86d7fa590827f23632c88d8e1c64f55991dcac67761022f259193809c3262045ea0a45911996a0e9ea7822f359193889cd2690e4229e1cc1e83bc6f5eafb4538867e0a09345e4507e01ad95efa635be4c5018958c979676c6575e56cb395a1fdb53e335e19d6e2e1bec8d4ac17ea0cf784f87e7f00be430dce374df32ccff14cb70080224c9324cd7101dde665b664b8842126650338061410e8b60fb10bfe62cf7bb047fe68c228f4470ab9d1c08eda306194cc376c513a9a051e05c02e0518a8c46ff2550598d551fa30e188bd4f14791708b8746555306211508f80f3d1e97e1bf98aa021b10a07fddc8348c0320ab050343b290b8251cb731c8c07c621984100dd450b52f392e9a02846185a33aeac8afd0bd0adfc26fff888534e22e59304a204ada24023488acaae62b0fd8ca870a6571449d64c56d2b22ba61410a82f1072010e0cc0f563f4a7e8933b87e5de2bb8c3d0e438c298480a80158f11c6c0ee1706607e30aaa382a16e2054204e2aee2aee016e429e429e00548696770663e6d16e3054004e9aee529e353e210582222541eaaa21a2c1cb1e059484fe24fb51bdd0f62599252318c0c49415b1995232318127988a5e4d40c6b0b09e5f033a2997e8d1f0705fe8cf04ce18f82c1163e1b040c14c1f8057310c530031f38996c7c911f7b4cda9984865de1ea46282b03c414238e95f02f1806e14a0c045c2030ab8c07c1f3a9f8ff16365ff2040b62dbf4f07b00081e20b2f6727a016dc814c9a57138fcb60d71629098a5609f04fa31440eae7ec501321c9ec29362931598a626095927c93e871049aa22281e1b22299d030253c199e30effa21fac64152287763a88d871d514a58c010020ba294222e4401900e2591f749080edfa52462084119d11060b322a01981e237c9fcffd1f7e3b412c74848839ecec53eabb2b981fb92c24749d8100202c4b0883ee870153180750ec54f84ce83b2204419980111cc1a735443903c874f9ffe8abf234144144085104fdbdd302aec29734bf240a3040104fc415f4c8428825dd4bfe68046481204f65834c6a78630786a691a8d9ce77ffbfb7db404df0dfb0c58461b153c903c39aa134038824bee647e700339973084ff77118ec512a819cc06735f7327f3861c935363683e44533a100c74c9ffa89dfc8984148882130824fd05852c804eea82a2554b888069004824b840cdcc3c84013372598bdb2e3201a4095c21cb53107a010f0e40f69cfc22fe7b7ff4847f3cd627140302a35883b7eb8ec7468084721736eabb455eae46e36003012ae20867c08bf26e1e5bbe8d9de808bf008bf7f573371b00980cf5b31049a212301e1a9257))))) (d 19 (wnX 0x4a1e8a6a311cf9fcfbfedef0629f6b0aa007a49f613eec14603d6b1cec4464b16cfde31ce40f627ee84a8c52484a8c2157a3949092a19c239fd729232544f88b0d4d0f60f1627f6feff01e50602621ee9e60a39a79e24e7b602f715229c239f0c80c8452a9c17433bf01e713f852d5239c03bf11e0c89f859d14f0d40f061ff6f81f5fd1103c6000d87f82da2e865844801fe3a0488d8a0640fa24ea7e78eefc0043f4123be43e613883e10477713e40247557e74f889e77f80073f14f895e2022fc1ce073913e1022fc85e557ba7e82fb53e3578008bf2b7810e243a05e38788452088890078696cd8187b3aa44b04cffa89217f84c212d0617252b37c291a80f44cab0000024c921551f9a00d99c0c918454b93ccffe2d89385ff84b08730010700f6a74af37f0a71ab03f20330012f083356f2962b6200e9e8068f8018364b30b68f510d35975188b7fe8d380109f38b65bde38b60045bd8558097b10f8af7b50991012d01182f7fb448d84ee7a024fc4568a485807d12753c13bf7e02c0fd96befda3fa117d85fe445f104efd571478c2fd809e490f02ffa92fd0bfe225f23817c85fe65bb02dda017cae2ff43c2fd2d7c04f9c6ee05f317f9c2fc16066b032f82c0fa1369a9f2701e22425a9a1225) (d 148 zow (d 156 (wnX 0xa33cbd14c20756a489c6742c9e6b73fb8ff871ff6be615fe0aa30d34783588aa77d69f1c8a2474696b4a3a3f61ab58abe011008b045bc238a3c5ac48d2af902e3d06b73f31df976b057c82241143904cf11318feeffa33fc6e825999093bb14ce204daa0d26247c7f0c9193326e0200422316e88c638b321aa0bbdc6b7466cc1b908210870d39aa11b41e1b22c77fc000101361f1406475a170812b0b0801e2c9f2f7397c0c5a8e219de6574a09ea65d29a0ce05f3327111fa63723b9497031f89f6f337012e46a71418f3a4e3f97fe89ff0ba0311a838819dc9a4f51289c8991d2268cc1789321c51d898e3238e23825f53adc998e08eb7164de4322719d3715e7f1ffa25f8592620896849027f24e56ad031ac931054d5408b23ae474046019411f6b3256e82fc505fcf258c7e5e6c67fe078e49c5c4c91ac9cef8ec5292690e38e3260d228647f645309b6f6678c7edfd9be188352c2a83db444867522c77f943ea0004165e1408c55a17081028c0881f3c530815ffd0d3facf8a6c2461251b58088446c130c5981c492b4547c70038607ee24c726382bf78b26980b97dbc9020e049092383908a6c69078b0189c3d1ea595ab20488c2fe96a47fe4ff01ce23841190f0403780772a044f6b0a3fe21d6b798759b80586b09c3867542891722c0b42b1475a5ef58c14604423503e0cf98fe8020e36a7e0492149dac06ae0a2561a1203e9558bf5067c3bff21fe430dc64272b806e9abe93fc444f5b804010a61227a7489481dde665b489e97108424f4a06700c2a29d1841f62b30effe9e7e00dfd27c9661592160acd09e04f25983bca7635952c9ddca58bb34160acdb661ef101a7e58bf86a114c0b80fa434a88bf0ffdfe10b5a675c4ffa0d6a25c035549e98beb6afc47d5cce211f0f07cde304103ba69711f17339c47b0acb749c2f8eeee3e1be96683acb243aef2aaf66ae947fde1a23a24b246160b00b0654b447bc8b0cb05654c2ebcaa00bfe89ac8185a2c22c6ef05912c23b30b41a241f41e3c24fe04de9eb7fb3c1fe89a8e0e1d8049e498db33ab06e4fee572aa0cf96e441ba765dc180303067c106f1c86725a2ed0eac5ba3b27e70ce441bb761dc9813027b960d39aa62281e2dfbbbbfd9e1fe8315cc84e42de431ecce9abc9506797c87cf57008022047806781f3c74e94ba6c593f30cc87cf172088227bac33abc6601101e038148ea60781ac1553fffe10ff3c0bf03658dc06207fe79a8edf2eae93ff94c965707038a633429b4566033e79a010e56df33585c9c4e4f2b0694d108cc0ff93ebbc3f8004fd37a1043051130a0741e6fff107fbdcc3bf04d9d8f702620dfe7be00d0e6f9dd5d79f827eb193b2ee0580b1671c687ce38bb2bedf7c419020fff19bb0ee4588b279f26661a734483d83d7ff0dfeae63fe0362c7f00c6f674d4c3e2ebfaaa0fb4e299165f82c0b226929da25926de9a36fe99961f92c4b278538b542cc688c690788ffe16ff6ba1351608c898823ece7c21a141e079c72b8f1fbf54655c030066043e1b16e28c8f9bcf8c32b69f4615c83106438ca9f5bff436feb3e4230988c3c050223082dfca3007946c6a2a513bb94a053e8a34140a8db4610f16d80c07cbca17f0e422991841e22424f) (wnX 0x6e419f68c2eeffaa2e125400220694468a1a421a2210b0b0bc0751b5bc2fe103452e1d83e44e263bfe20810288c841a280c838ab42e102051c1283e7548a34bff53446c2e4a0829b90025ec30fe0a785f024482464400c211a6d220ba1e455e177869d18a0980f7a15ecffe0fff518ab09e54c0508f40a31435a63456254ec94a584fc14e0afd794bf859914a8920f103b7fe161ffb666879cc7389e7429e314c3cf9823133a00d54e79fe7135a206866600cc235aa068435979f3f3ea7b5a306866608cc3fd99008a914e0ec0f12ff0effb02bce321e62847a0518a1ad2681552a7644b88a1940288ba8a4567ad4f5c650ca1147fd600c3229b1641e721a13))))) (d 19 (wnX 0x27548963d07dc6a7fc4be2a9a953fb54c7e29b4bec2f971ec478cbe497888e32f9064099912dfe17008f425bfcf97d6e4b7e7e47a7c3d46a606807cbacc0088308fff947e523ff9c7e7154053b11515e260a8c92a08436c8f811f21086f52b6c40a79086dd1f4fc4148a505d07c105e17ff4bd4bfe0292f1f8a62e1e14b160016ad50588e2395b50532e05d0adaae148e9ffc25cadac29974f8b0d747ff97d5518fff48fac7c68f847ec1e0016d2b293851f3052c0a17f43ee5f0a47f959770f51b111381e721a0b) (d 171 (d 122 (d 16 (d 148 zow (d 156 (wnX 0x56a7548964b94cd6161e8f52265a31ff703e602c103eef86096e8260ea03a17060f29c32efb8a6e9670cc578e3cba162650b10b00637bb15d69f30fcd81d34629ca991628ea8c29a650327140b22e9794bc5332c11c7fcac12736443883ccbd49d2ce332b91e797458b28b116019dfb27da7b8fdb48c67247d2c447d8c11f8658dcc90592fd9dcb705ba47dac047bf9978668fd3ac89cac2fd419ef09f0fcfe017c861b9c6e9abe93fc532dc02008530cc9d224d7101dde665b664b8842127a50338061514e8b80fae41887fc4708f4d326ff86ffabb5a0d8a69c586b10da9add1e2d874ee8a66b73a620ebac4d6ba6c469ac68e243f578b63eb035adc658bd89bfbe6b3ca9fd7c4fe2916e7740e1290526f1a366c969b93103c9d67881538427e0e01c39e4b3edca1c438d1e39c013f4708e21c6787cf85fe43bc9ff6b20d2300c829c4c57184e35bc1252ccc5088e5804c422bcd5330da524df814c5d0049410e8ae0fe67bc273babe50fe361c80b0f9cbf0760e5fdbd0ff87ffefe1c578fc38f733a743a742624d5592755e028051011f29c6f93b426cbcae9d8b95f386714e8bc8510a27bb22661c735403783d58fe014ff40aef4a27f885ffdfce314450d200563c9c63a595c771e0d83f3694aee0a815df0b72348827029c0a7302bbc16e20ca3a39a487e0d9f33796e669004e453914e6fa7c84546a8896078ab0df829ffd459106c0acc71b0318141c393cf5d8c5d143c131cc6383670a2e42ecf27a4c7522e307a414a0aa0f10fedf1ff2a4f831a95aa14e4633b97c326a573a795c5e57303529cb4e0d606b2181b61e0071078a9ce662293ab97c7268d337981ad4e029397583589ac871f46e7f8f0fe0013f3a4f420860a226140e03d4fa707dc5f0a7fd53524e4152a67f0a1edd2058c2b39e3f4e05c8e350a2a413b8520a506a1b4d0aa1d78850f0f9bc6a165402774a494a1c6f4fbbfe1c9f310c014fe397feb97535bf88a0b971f8f60a8aa46cbe98228d8209f12245c8fcea8ea28372c1cb43aa3defd22843f86a73aa3b8a0dcb272cee2788828d4f1080f4d4e17c04f17fd2d4b58212cff35596412674a8c88da2105f0402211ba94214cdf319a5c8db2190888714dfe53fa7ec802338a7ff54f5275f0f52a78fc9cd3700711a8a29e07acae9b2460fca7d53d4d4e0a7429f5b4f47a9074de1d107119729f56f5353929d0e1e9353c3f03c7687affdd2617aff93d65e6400d09eb07ae61b4c1783d52a122f9c01aa8176834b89df983a406841f342f0faab78343038207000e43c4148a6c73079c86a70654c2c6a57d3d9e7815570a427792bda281fc71f6d19252330c0c4be648ebe5497d198127ca9e4d40cd31319e1d8a6f7afa7b3cf02aae1484ef257b4504b8e3eda324a466181897cc91d7ca92fa33024f953c9a819a62633c3b14dee620c9b1ecea7932a44be1ff19f12785c832d9c1621806d9aae553a243f44c4b15c0000058f1990a3c18ac4a78be6358c02024a2af984151900c00f8112fecff67d7f972632f671686ee6aeead27e8e696ae0000b1ecc9947e0d5a53eea74c60dfdcc7ac7810139557cf16dde221b36a226ffabe3ffd729d6474216cc8c8859de9d95f23aa17f8a74485fa391cb4c8cb23807400e88472c9d4f464559192bf7610c9f4ed4e472db2330e841d09e644ebf9072cd4f1100f993727cfe8ff07e604127e3c38673f60e337120f83ca7b7bfde7c93c5d06ce2180cdf32bdc168a72b278fc56c4f4e2bb13ca7d1dc4e5637b93db8fc3e0f19d4ec5673c9f51ffb071e4bc81cc5c41cff4e95e07e4fe37e03e17e8ee22e25e6ee109fe0b8861939eb4e97f719718a32228c80a33899398ccdf137d3ff65be27fc1790398b883b93a97a8985fa2188b8979a187788594b891c98f494fa7c31971f40f407448b133731791e824b) (wnX 0x326c7b3a9e5225820270bac907fe483948facd07612617fc0ff94331e86a3fce0b888f5c9dc09d6116002c108f5e9dc43dff0bfe493da47ae6ee0c58146a0771c202601ea453a3f03d7fee4f6012e97fe4ba5705e9887180d2823087a45500ab0ce780359e6212b43e309a489b00eb3560ad62084f402cc8a746107c28886cda7548960ccf01afe41ff48351a3e1ae4831f88c7ebf27ebd4257e95a3c8ca1fa6b9904268850fe3bd5ae975fa1acde50fdb5cf4826f0d213ddea199c0724d4e8f00f20ff9f8ccf1afa41ff441b1ae441820ec118fcbf27b5eb2bb25689a1f1e46ba2689c78cf7f477a9ae972fd06b37f1e66b9b4823783484f3bd73300e51a9e1f01ea21a8215))) (wnX 0x48a15283741a3659c7fc050f3c61c61c6671fc449719f99b2f802dfade40fff3ba1789d8838f4b865addfae216b765e7e5efebe20b7e4db796b77eb85722b8ee1c8343c3b83cd4fba9ff2ffd7c1f30cfbc9ff00427fcff3f58e14726161603e713a6d52055e6fe7ffab7f432be0790c069323191e261c8a0a86a33c2a40c0743cbe7b4239764593a8226315e791e7f7c059a7a889a1e67f90d0a0420234f7831f83855858420f0d89a44b05c5ff853e4701c0732ee0d21ce92bcec114cc2de263689ebf13e7e27d1d1983be8efa9d8857dc3700bb371dc58a38ffd7d25ff89bd1c5caf84a1c1ea92b9c6c2530d8b72699b57fcfa26cf89b468cc3bf1dfa773acd6057b59d8af3f41a41020b802a6e1300832011a490621124946520c04ae0ecbe510661b511a7146ad7c7e1fff6176c2e2c3d8ad130f0c3ec2b083d1d6b0048a3288211b86fa2b5164a22b5f4b819f2a2e0615afead62f952e091140a56b0ad65f7ca6b8097019d5a930b01059aa12341ed4ffe312201f1d800e5a200b00f9be0a08e0a0ab0d0a01e3ff8a22201f1ac606228800b00f9be04821c142561c1583e26953aa44b15a7dfe40aff797fe05dff89e5ca63d799e5ce0470056c01371098c35a74557d8ad30ab4c2569fb14c4e48e908ac1e233200cc885313d23a57f5bdb4a62734748e26416ff8044cb18993845a8a789b07b0f7e2bd917fafe3317fc8a2e6e0cd2288b130b750525e275e461358110af572c2461f4f865f291a3c347135fc30f7b2f63dcbd9d86a094e0e00f3921492261d2249121c6021c8e400700664e1231)) (wnX 0xa6104a20cc338a33e3f7ff3305e356009874a94f89e11e63c989107d017c336dc101fc8048cd8c07e0f910eb53ff8c4916003968802c03c207e4f828238282ac3428078ffe28890b18188a2002c03c207e4f81208705095870560f750983080489141884492519483012b8335794519bf9eeffd4ae42eca8b8cbb02ee437c205845f008e36fd38fa1bf11be3dfc41b2c36353e336d9786c20d986d8c3948c5c6007c88a5b8ffc510100f1aa636121e48a0368be2e122561a1303e74d416568253c7e20bd9fd2ff0cbfb24c24f0485a98c32420a5b3de626470857898982f6cf2408010108811fb3e020460fe49ff28164f3f24881106084f1b84e238f3fd3ff473fcee60efc131228c8898834f67c68073ee54be58cb09818f604fd632645dc130264c628db38b22be5ddff8cd907724c499b386746661c7354a3e83c933d0febfd1bf22623c08627b288086a33b91ac330a29c230e9f58ab162adc183940a3172a44970f2c28a6c78590788b1ff9fe90fe7d0c2e4291841e667022c043921ad144045563045bca94be0201301ee2c6e252526e50f90884438614d8f8c40f2f70fed3ff466ff1df418c5214088863105a795c3b15ed337511520704dc57b27048670bdccb7240c82213d03190c4708893745d033088bf1051b1c1dc1e42135aa31030f0f3c27fea7e89418509a5098213981189418dc3980c0ade21c388e18f8790709941a5038c408481a27882d1ca8bc0f9d0834e38f8ff4bffa373fa789ed29909e20d2fb3b1e806e79074d85593c58f231c5271c7cca326448c2268c19006411911d3d24d1024dc984bf344dec899846c813206f34c84546a888e078ed8f7c3f82ffd11dfc7da0bd8e842f1041799dde8047721137487eef23b9f7ce2655f23a13ec0920494af881dbe0e44e62744bebe67432491246f7690824d901000f0da44b09c6792ea45ff89e21d493b0e3ba7604499898a72262246798f28693c14b435261f9345e197e9cc28e6c64550798e1ef32ffedf42bff013f88b944fe62e02f6bb98204e864b0bb88ec24a1ef589fc1f512df3633a5bafc71862118c0ba0f41a41020b802a6e33)) (wnX 0x1289d5228cf2205b3fc4affefe81b11e4818f564f07cd13516cc4359bd9372399e4109ad80b6219ec478a3e2108c468744d08f3799e6109ad85488a48771151a9c1d01ef4dbfd13ff187ff57b3d13f6c7c93f173d87731dc76f2bd9ea738ede4db88e6ac995ee58f992004825eed2188243ce3e47397c1b7f6f7b9e3e6481120871051a9f2001f22398fe07fc00040961f283ad17080ab0b0801ea6833ea70580cad04ac9662bffe2bfe1f0611d20d0a0c05674f01391ac12e52319aa8d4f3e22f10d24bc27681a135b5ac32e97978c697f0d4229917c1e46bd1323b9fc6ffdfc11692b12c011d4ee2392477cce20fcf20d4b46c43474e94b92c2a1e158b6a1a167f748b30c31a9e17c1f4aac5fa0673f43f87ffbf845ccb008f4c4474abc83f79255689148dca28747a58a6f4a2cff15c80614d4d0a20f3d1e9bfe017e9f82135a07ffb5c81a1700607c8aa1345ac254e1571c4270214e4281f1d03040831353dc22ec8842982cc8a786007aeaca48f24fc0c8f07f1bff57ed091591f00939255a23e257fcaec2833c827ebe5da5e00cfb29fa2f95ab68ff143e619b3e1d9fe525cc30c6a806b0796fea1fc1fffe10b885002dc4257212a5a8850338bc2f1944b2011c00ce2f1c4710951d3a4c54e4191bc4502df1306141100c60f45d0ddfe157ff5df218c21d229046360ec37b55254bd38ac58f129064501142cf163c209ae62322904ab2bccf7b53f1e3520c8a222999e90f4a29e1d81e32abfc4bff57ee60efc136763dc099df195fba8f46221d4097ac64ecbb82204498d0e9c51765cd40839fe353e33761dc9112227e308aa1c735423903d6ff11ffabd7426c8c899dcf84351e71cae3c7efc459a32ae0180328b0ae86c5b8a323eacc7e7c61a7c59230ae4188321c614fc2dfc31fff539910d33062434e168457247e609c783a91f3aa228fc4c18cb6016c279c31fa1e70b0628fcb089e3f53e3f1b0632d845b30f31882914e8f00f417f8dbff57bfa14c4c28702299df0601f51d9b84aec11fcdd4e057f001800d98680f10f89c0b06b631fe0c43eb738180c806870f49a9c1b81e721a122d)))))) wwK)) h (by decide +kernel)
private def zct:=tree85 d (rL8 [zqd,zuT,zqo,zzC,zwn,zwv,zdD,wz5,zaC,zBj,zAn,zk1,zHI,zqs,zcz,zhs,zHB,zx3] zqd).get (rL8 [(uAR),(uQ5),(uUT),((fun t=>jU (t%268435456) (t >>> 28))),(uXl),(uNB),(s 6 12 5),(uXt),(uXq),(uWc),(uAO),(uXo),(uLt),(uKZ),(uGe),(uXm),(uXL),(uGi),(uLW),(uJR),(uLu),(uJQ)] (uAR)).get (uAR) 8 5 5
private theorem uCo1 {c:Context} (h:known c (follow (follow (follow u00.get 140 true) 154 true) 25 true)) : False :=
 Gap74.udq (d 141 zqd (d 23 (uAR 0x308872a617) (d 151 (d 171 (zct 0x1e9309d5227d44a325f3fc0587254cbd34259b027b0018c31825f81904bd1c25ea5912012fba8a94425ede71128a53fa55fa55f8aebf13ede94c3d2983aaa2ec67da4fb41a6305c313a88f3c4e244c4170044f9bbe383c26886273c1e53a886884d13fc5d30e6e83c268afe1ca4536390fc0c09b4c041816ae6bfa1ff90ffeb306b38727c38043f8609d4f5c0288e149a3eb93590d006bf3349a84d475c7ed457351353f9a80529da84d57e1a83538360fb14a264930a31bff488023cdb31026c1b98612438c17229022a444897d15612135a884bee53eb090bf859914b89a3ed2912d864e94c2c9e1bff883fbd8063d9224a30448837d9c18e02569f8ade9893280d3788b01d8f6d88a64760af3f84ad020c1cde1f11603b5b8618d4f0d23ea4ff943f78281f1dc0b01d87c0b03541d4fbfff461fc1701330310332e009203105fe2ecbe4e986a26a9282623e4f421092d364210723849338feec6ecc756e84212bf0e41a9d1a87c69ff540a0781ad058071fa00c848818483e3e144b4a61229d5227d466dfddb7fac8063edb33126c3f1cc0c7808bd1e78635a698c9ca02dafb8b127f72bb12a6b209e117d3f7162bf0d39a9917c7c8b7e1bffe9640117ccd804e02722c88d8e1c6045e00b3e62cb0648b124813c78c3c70ac813d18ea5914196a120b3e9f8e1595fc3908a706e1f2a452a98794625def57ff6158e6aba557055e62204158d7f069c997545f8958004bba046597bcbf78e67019d47c25dc531069c51ad2ce859d17bcaf99c30f5229b1d87c592c6e360877f6e60041000169420c41c20c281d1f21dfdb9a040005a50831070830906c7e10f8fbadfe9d8031e107f21217631e29890ad13e3e718025758c8bc78c18c4649a464293f8f83b310a757b1f1e412ba790a49dade33a39f1f75bfd1d831c107f2090a0fcc78a61212d11f1e58c12aa82ba178e0ae088f2192348c8527f1f03b310a74bd8f8f29553c852476b78d87f01901c0f901e0f4079b9da751bff576806f676311c1ec1201ec027a3ac1a5769348f01313e0be1f1192e13e9e0264ff8c472f16362743337ffd10fd05bb044b358c11fccf686e7091c52b48514d7313cc642d73018576fee829fc622d6e2793a54274ccea912c9f51852b73a56ee1c3c14625384a2438094e7209b860d8a04e070942e47089aa45583762ea84e09eaa8e097ec4a1777542705fc3928a68691f38ae33d7577600c782642444a1821277c60095a7b158e8c486a5d3622609db312b9828eb749e095d3b1130bf1605ca9ff5f0bc0fe1ff46ce460e6f0fc0ce8ee1eaa9e5847b1720bf58bfec5922ca7253f8cf4f62e9f1658a01e446890a55) (zct 0x1e922981aa753ca44920946627bd3ffbad8d4e662094e0a7968201d191e08a143eb47888e22b16c22a0071200a0f14056242c4005961d1c95a08a29f400e257f0e4a29c1c07e2d184c79f95ff5fbb0f95944a89929a95804af2e8906a1ba786c0b8ad5048e9e94e8dc2f6d54e33111323a715cc4b7544c6e2662601d9e6e86c29d38cc57c3d24a84801f8b449f5197f9fc40c7d2881e1e0ecd18230469049191c98134ee97ee4ec8729727637c2391ddabe4be274ce26f4755eec6fafc5daf5ffa20622063e93c783b34608c11a41246472604d3ba5fb93b21ca5c9d8df08e4776af92f89d3389bd1d57bb1bebf176be7fd3c248ed60ee8e02aed5b2725615d85b09f896476616c7e27ea792a23eb1fa4fd6a23b3e8d53393faaa12d4fac7eafc61a713feaff9affa7c700abb56c9c95857616c13f12c8ecc2d8fc27ea792a23eb1fa4fd6a11d2c1d5f46a99c4feaa84b53eb1fa9f60eb1a67e0a94b386951aef3fcfff609847719d8b899c33d804a60eec9e129e311bb25d11861f23a15d279d0fd809744b8ce177e39d0aeadd8003506a6c661f7fd5c6982f0e3fc81f6335867091130a0807e7548530b0fb9b3faf90d71e26d0bd94204dd9679faad65ce7c9e49f415a47372748cfa9a6179bd1a78f1acf1303f927d08f6c2084a88631f19f9b3fd7cc35e3c642865086066ecb9f27a8baaeb2f3cfc9e64e5b63733b2339534e193e6f1ae7c4c27f32729b5b1765c59e6cff3f70fb84fc78c850ca10c0cdd5f064f51747d57e79f93cc9936c6e63eb464a5bc327b1e27c1a9cc9936d605d9762367548a333f3fbfff759878054ed7d8cc97c2fd889b3c2708fc247cf2672545c124e16727a72baa3389999c33f552138a74e1674fba8ba88cf1e7f8ffab8cf0661c8fac6630de1222614100fb11a26613a9e5228c6bef0ffeacc0d638731a8a1c0087d8604ea3d700520149c6b89ac4345cd13505ad2d4a6b09ab01af91a80294f6a0b5afe1c84536340f9f67f83fe8818c849088a00013a42389882105a5058e060984b03e455f4169fc1840d14e8903ef548d12d29848a713aa45186ffe0a7613602bdb6c51361b93ec3ac02ed1f7055694548052ca61289f30fe92292e1774f3094b7a40528717b2efc3ffd7ef3384b25c4b2387e100eab8367f2d0b2151628c8b27c6572c8015cd055cdb528cf1996bf155fd8a592519ab9a3359d29858ee3fdffa41f0e8633080100e93113a4105b99d884a3405f2e860862343302742c8cf630573a45c5893dd9ca539813a13d6e31bb9ff287ef0503e3b61803aef82606a83a9e771fdbff460f874319840080749889d20820b7b3b1094780bedd0c0825486604e80919ec60ae749b8b127bb394a7302757e31b7a5a30dff5f16f66d8991b06ec21a787e23a504e574e4b54e9381264f70b4068113478b0fc82cfee049a7e818a6cf3a9e37ffc45bf4b20117d8d844e84521b0fc1cd170b393d16a83445912518c6c712293d8e24f23914906bbf27d9ca2c07a0e1d8e2455f8724d4e0e03ea46890a5b)) (zct 0x4c28c7bff540447b92f703de4aa400b8683144811f1494855d2ebaea0d4aeb21c9051e208fc32753ca4031e82bfe2bfebff302bd880880ae811f7e133182d2eb2289c566f304d9113c137022312888ae08f208f2b178fde7704d9121c2c1853540350fc4efc279feffea160e01f0ba82041fa0b411901cc42e0bec02849f547d501f2487c903e4d0f90a40820fc4107e6fb08a0afb601f24c7cbf882514d8ec3e7fe1ffafb9ba91b95aa81b9c54cf0bf88287b1b331f99df12e2c14435281d8fbd5295ffa836b7e16039f8207f864244ac241e1f1211)))) h (by decide +kernel)
theorem uCkn {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56:ℤ}
 (r0:xso x10 x33 x12)
 (r1:wed x10 x33 x12)
 (r2:weu x33 x13)
 (r3:wdV x33 x13)
 (r4:0<=x39)
 (r5:wpb x39 x33 x52)
 (r6:wk6 x39 x33 x52)
 (r7:wdf x42 x13)
 (r8:wuj x42 x52 x33)
 (r9:wqZ x42 x13 x52 x33)
 (r10:0<=x44)
 (r11:wiO x44 x52 x13 x10)
 (r12:bZx x44 x52 x13 x10)
 (r13:weu x44 x27)
 (r14:zfW x45 x33)
 (r15:wvy x45 x33 x10 x30)
 (r16:zbD x45 x33 x10 x30)
 (r17:wdH x46 x10)
 (r18:wdH x46 x45)
 (r19:wqK x46 x10 x45)
 (r20:0<=x47+x56+x4)
 (r21:0<=x47+x29+x5)
 (r22:woR x47 x56 x4 x29 x5)
 (r23:wqA x28 x34)
 (r24:wpJ x29 x35)
 (r25:wqA x29 x35)
 (r26:we7 x32 x14)
 (r27:web x32 x14)
 (r28:0<=x36)
 (r29:zJ3 x36 x52 x13 x10)
 (r30:zuX x36 x52 x13 x10)
 (r31:weu x36 x15)
 (r32:wdV x36 x15)
 (r33:0<=x37)
 (r34:wiO x37 x52 x13 x30)
 (r35:bZx x37 x52 x13 x30)
 (r36:weu x37 x16)
 (r37:wdV x37 x16)
 (r38:wdf x38 x28)
 (r39:wfS x38 x28 x29)
 (r40:we7 x10 x17)
 (r41:web x10 x17)
 (r42:woy x4 x5 x18)
 (r43:zGy x4 x5 x19)
 (r44:we7 x29 x20)
 (r45:0<=x7+x6+(-2)*x21)
 (r46:wwQ x7 x6 x21)
 (r47:we7 x7 x22)
 (r48:web x7 x22)
 (r49:weQ x28 x55 x23)
 (r50:whw x28 x55 x23)
 (r51:0<=(-1)*x40+x56+x4)
 (r52:0<=(-1)*x40+x29+x5)
 (r53:zLx x40 x56 x4 x29 x5)
 (r54:0<=x41+x40)
 (r55:zti x41 x40)
 (r56:qVx x4 x5 x24)
 (r57:qUV x4 x5 x25)
 (r58:0<=63+(-1)*x4+x5+64*x25)
 (r59:wjT x29 x26)
 (r60:0<=x43+x49)
 (r61:jzM x33 x10 x12)
 (r62:0<=x10)
 (r63:0<=x30)
 (r64:wnY x10 x30 x48 x54)
 (r65:wik x10 x30 x48 x54)
 (r66:weQ x52 x48 x28)
 (r67:wed x52 x48 x28)
 (r68:0<=x33)
 (r69:wdV x33 x52)
 (r70:wgw x13 x31)
 (r71:wdf x32 x39)
 (r72:0<=x54)
 (r73:wgY x54)
 (r74:0<=x56)
 (r75:who x48 x11 x0)
 (r76:wiS x48 x11 x0)
 (r77:wed x3 x11 x29)
 (r78:ww0 x52 x33 x13 x10 x4)
 (r79:wed x42 x10 x4)
 (r80:whN x48 x28 x10 x4 x27 x3)
 (r81:wdf x50 x46)
 (r82:wiF x50 x5)
 (r83:wkO x51 x47)
 (r84:0<=x28)
 (r85:0<=x29)
 (r86:wdf x54 x34)
 (r87:wdH x0 x35)
 (r88:wdf x0 x35)
 (r89:who x32 x14 x0)
 (r90:wiS x32 x14 x0)
 (r91:0<=x51)
 (r92:0<=x5+x31)
 (r93:0<=x50+4*x4)
 (r94:whN x48 x28 x10 x4 x15 x3)
 (r95:zHm x28 x33 x10 x3)
 (r96:0<=x55)
 (r97:wnn x7 x31 x10 x4)
 (r98:wqo x7 x31 x10 x4)
 (r99:wlJ x8 x48 x28 x32 x10 x4)
 (r100:wmP x8 x48 x28 x32 x10 x4)
 (r101:wki x6 x48 x28 x5 x10 x4)
 (r102:wk9 x6 x48 x28 x5 x10 x4)
 (r103:wj1 x9 x48 x28 x55 x10 x4)
 (r104:zbh x9 x48 x28 x55 x10 x4)
 (r105:wjW x7 x8)
 (r106:wjW x8 x7)
 (r107:wh8 x7 x8)
 (r108:wfS x6 x9 x8)
 (r109:wfS x9 x6 x8)
 (r110:wfS x8 x6 x9)
 (r111:wdf x11 x1)
 (r112:0<=x1+x11)
 (r113:zB4 x28 x4 x16 x1)
 (r114:zlb x11 x38 x1)
 (r115:qee x31 x32 x51 x11 x48 x17 x1)
 (r116:woy x4 x5 x18)
 (r117:wsp x4 x5 x18)
 (r118:zGy x4 x5 x19)
 (r119:0<=(-1)*x4+x5+16*x19)
 (r120:wdV x29 x20)
 (r121:zhS x7 x6 x21 x53)
 (r122:zru x7 x22 x8 x53 x9 x28 x55 x23)
 (r123:xki x31 x32 x51 x11 x48 x1 x4 x53)
 (r124:qDn x31 x32 x51 x11 x17 x1 x4 x5 x53)
 (r125:joj x31 x32 x51 x11 x48 x17 x1 x4 x53)
 (r126:qyP x31 x32 x51 x48 x17 x1 x53)
 (r127:qYx x31 x32 x51 x11 x17 x1 x4 x53)
 (r128:xAv x31 x32 x51 x48 x17 x1 x4 x53)
 (r129:jOA x31 x32 x51 x48 x17 x1 x4 x53)
 (r130:znE x1 x11 x28 x56 x29 x55)
 (r131:zsc x28 x56 x1 x11 x29 x55)
 (r132:zsc x29 x55 x1 x11 x28 x56)
 (r133:(0<=x56+x4+(-1)*x29+(-1)*x5\/0<=(-1)*x51+x41))
 (r134:(0<=(-1)*x56+(-1)*x4+x29+x5\/0<=x51+(-1)*x41))
 (r135:qVx x4 x5 x24)
 (r136:0<=(-1)*x4+x5+32*x24)
 (r137:0<=(-64)*x25+x2)
 (r138:wjT x29 x26)
 (r139:woF x29 x26)
 (r140:jTX x10 x30 x48 x55 x28)
 (r141:jCa x48 x11 x56 x29)
 (r142:wdH x51 x43)
 (r143:FaM x56 x4 x29 x5 x49)
 (r144:zLx x49 x56 x4 x29 x5)
 (r145:xXa x5 x1 x11 x32 x48 x56 x55 x49)
 (r146:xeW x49 x32 x48 x29 x28 x4 x1 x11)
 (r147:0<=-1+(-8)*x31+4*x32+6*x51+(-4)*x11+(-1)*x48+(-6)*x17+(-6)*x1+5*x4+(-2)*x5+(-5)*x53+(-1)*x2)
 (r148:bZa x26)
 (r149:bZV x11)
 (r150:wyk x25 x56)
 (r151:qjE x7 x53 x22)
 (r152:bZV x17)
 (r153:zhZ x7 x22)
 (r154:woo x44 x27)
 (r155:(0<=x33+(-1)*x48+(-1)*x28+x11+2*x56\/0<=-1+(-1)*x33+x48+x28+(-1)*x11+(-2)*x56))
 (r156:bZa x12)
 (r157:(0<=-8+x18+(-8)*x25\/0<=7+(-1)*x18+8*x25))
 (r158:(0<=-4+x4+(-1)*x5+(-7)*x18+(-1)*x19+(-4)*x25\/0<=3+(-1)*x4+x5+7*x18+x19+4*x25))
 (r159:bZV x24)
 (r160:bZNr x13 x10 x30 x46)
 (r161:wgM x13)
 (r162:wyk x25 x13)
 (r163:woo x25 x24)
 (r164:zsL x24 x25)
 (r165:wmN x16)
 (r166:wgM x15)
 (r167:wmN x15)
 (r168:wsR x20)
 (r169:(0<=-2+x52+(-1)*x10+(-1)*x15+(-1)*x22+(-1)*x28+(-1)*x11+(-1)*x4\/0<=1+(-1)*x52+x10+x15+x22+x28+x11+x4))
 (r170:xrk x14)
 (r171:zeo x28 x23)
 (r172:Xam x12)
 (r173:(0<=x33+(-1)*x13+(-1)*x48+(-1)*x28+x11+2*x56+x4\/0<=-1+(-1)*x33+x13+x48+x28+(-1)*x11+(-2)*x56+(-1)*x4))
 (r174:(0<=11+x10+(-1)*x52+2*x28+x4+(-1)*x1+x11+2*x56+(-1)*x12\/0<=-12+(-1)*x10+x52+(-2)*x28+(-1)*x4+x1+(-1)*x11+(-2)*x56+x12))
 (r175:wsR x23)
 (r176:qCy x13)
 (r177:wj2 x19)
 (r178:wj2 x26)
 (r179:bZa x25)
 (r180:zPc x13)
 (r181:(0<=(-1)*x30+(-1)*x16+(-1)*x22+x48+x28+(-1)*x10+(-1)*x4+2*x55+x11+2*x56\/0<=-1+x30+x16+x22+(-1)*x48+(-1)*x28+x10+x4+(-2)*x55+(-1)*x11+(-2)*x56))
 (r182:wj2 x15)
 (r183:zE4 x21)
 (r184:qCy x14)
 (r185:zRl x14)
 : False := by
 have r:present (jYU x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56) u00:=⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,⟨r6,r7⟩⟩,⟨r8,⟨r9,r10⟩⟩⟩⟩,⟨⟨⟨r11,⟨r12,r13⟩⟩,⟨r14,⟨r15,r16⟩⟩⟩,⟨⟨r17,⟨r18,r19⟩⟩,⟨r20,⟨r21,r22⟩⟩⟩⟩⟩,⟨⟨⟨⟨r23,r24⟩,⟨r25,⟨r26,r27⟩⟩⟩,⟨⟨r28,⟨r29,r30⟩⟩,⟨r31,⟨r32,r33⟩⟩⟩⟩,⟨⟨⟨r34,⟨r35,r36⟩⟩,⟨r37,⟨r38,r39⟩⟩⟩,⟨⟨r40,⟨r41,r42⟩⟩,⟨r43,⟨r44,r45⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r46,r47⟩,⟨r48,⟨r49,r50⟩⟩⟩,⟨⟨r51,⟨r52,r53⟩⟩,⟨r54,⟨r55,r56⟩⟩⟩⟩,⟨⟨⟨r57,⟨r58,r59⟩⟩,⟨r60,⟨r61,r62⟩⟩⟩,⟨⟨r63,⟨r64,r65⟩⟩,⟨r66,⟨r67,r68⟩⟩⟩⟩⟩,⟨⟨⟨⟨r69,⟨r70,r71⟩⟩,⟨r72,⟨r73,r74⟩⟩⟩,⟨⟨r75,⟨r76,r77⟩⟩,⟨r78,⟨r79,r80⟩⟩⟩⟩,⟨⟨⟨r81,⟨r82,r83⟩⟩,⟨r84,⟨r85,r86⟩⟩⟩,⟨⟨r87,⟨r88,r89⟩⟩,⟨r90,⟨r91,r92⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r93,r94⟩,⟨r95,⟨r96,r97⟩⟩⟩,⟨⟨r98,⟨r99,r100⟩⟩,⟨r101,⟨r102,r103⟩⟩⟩⟩,⟨⟨⟨r104,⟨r105,r106⟩⟩,⟨r107,⟨r108,r109⟩⟩⟩,⟨⟨r110,⟨r111,r112⟩⟩,⟨r113,⟨r114,r115⟩⟩⟩⟩⟩,⟨⟨⟨⟨r116,r117⟩,⟨r118,⟨r119,r120⟩⟩⟩,⟨⟨r121,⟨r122,r123⟩⟩,⟨r124,⟨r125,r126⟩⟩⟩⟩,⟨⟨⟨r127,⟨r128,r129⟩⟩,⟨r130,⟨r131,r132⟩⟩⟩,⟨⟨r133,⟨r134,r135⟩⟩,⟨r136,⟨r137,r138⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r139,r140⟩,⟨r141,⟨r142,r143⟩⟩⟩,⟨⟨r144,⟨r145,r146⟩⟩,⟨r147,⟨r148,r149⟩⟩⟩⟩,⟨⟨⟨r150,⟨r151,r152⟩⟩,⟨r153,⟨r154,r155⟩⟩⟩,⟨⟨r156,⟨r157,r158⟩⟩,⟨r159,⟨r160,r161⟩⟩⟩⟩⟩,⟨⟨⟨⟨r162,⟨r163,r164⟩⟩,⟨r165,⟨r166,r167⟩⟩⟩,⟨⟨r168,⟨r169,r170⟩⟩,⟨r171,⟨r172,r173⟩⟩⟩⟩,⟨⟨⟨r174,⟨r175,r176⟩⟩,⟨r177,⟨r178,r179⟩⟩⟩,⟨⟨r180,⟨r181,r182⟩⟩,⟨r183,⟨r184,r185⟩⟩⟩⟩⟩⟩⟩⟩
 exact (zwW 140 (zwW 23 (zwW 105 (zwW 6 uCot uCou) uCov) uCow) (zwW 154 uCox (zwW 25 (zwW 23 uCoy (zwW 146 uCoz uCo0)) uCo1))) (load r)
private def zgl:=tree85 d (rL8 [zpt,zk3,ztW,zmm,zmE,zz1,zxW,ztf,zCu,zv7,zpO,zk5,zBd,zqO,zsB] zpt).get (rL8 [((fun t=>jU (t%268435456) (t >>> 28))),(uG),(uB5),(uKF),(uH6),(uE),(uHz),(uGD),(uKQ),(uNP),(uPH),(uUJ),(uT1),(uXr),(uFs),(uHY),(uQl),(uXn),(uMu),(uYH),(uX4),(uTC),(uJ0),(uLt),(uLI),(uEb),(uAO),(uOI),(uYF),(uKa),(uR5)] ((fun t=>jU (t%268435456) (t >>> 28)))).get ((fun t=>jU (t%268435456) (t >>> 28))) 7 4 5
theorem uCko {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45:ℤ}
 (r0:weu x28 x12)
 (r1:wdV x28 x12)
 (r2:wuj x33 x41 x28)
 (r3:wqZ x33 x12 x41 x28)
 (r4:zfW x35 x28)
 (r5:wvy x35 x28 x10 x25)
 (r6:zbD x35 x28 x10 x25)
 (r7:wdH x36 x10)
 (r8:wdH x36 x35)
 (r9:wqK x36 x10 x35)
 (r10:wpJ x24 x29)
 (r11:0<=x30)
 (r12:zJ3 x30 x41 x12 x10)
 (r13:zuX x30 x41 x12 x10)
 (r14:weu x30 x13)
 (r15:wiO x31 x41 x12 x25)
 (r16:bZx x31 x41 x12 x25)
 (r17:weu x31 x14)
 (r18:wdV x31 x14)
 (r19:wdf x32 x23)
 (r20:wdf x32 x24)
 (r21:wfS x32 x23 x24)
 (r22:we7 x10 x15)
 (r23:web x10 x15)
 (r24:zGy x4 x5 x16)
 (r25:wwQ x7 x6 x17)
 (r26:web x7 x18)
 (r27:whw x23 x44 x19)
 (r28:qVx x4 x5 x20)
 (r29:0<=63+(-1)*x4+x5+64*x21)
 (r30:wjT x24 x22)
 (r31:0<=x34)
 (r32:zti x34 x38)
 (r33:0<=x10)
 (r34:0<=x25)
 (r35:wnY x10 x25 x37 x43)
 (r36:wik x10 x25 x37 x43)
 (r37:weQ x41 x37 x23)
 (r38:wed x41 x37 x23)
 (r39:0<=x28)
 (r40:wdV x28 x41)
 (r41:wgw x12 x26)
 (r42:0<=x43)
 (r43:wgY x43)
 (r44:0<=x0)
 (r45:0<=1+(-1)*x0)
 (r46:0<=x45)
 (r47:who x37 x11 x0)
 (r48:wiS x37 x11 x0)
 (r49:wed x3 x11 x24)
 (r50:ww0 x41 x28 x12 x10 x4)
 (r51:wed x33 x10 x4)
 (r52:wdf x39 x36)
 (r53:wiF x39 x5)
 (r54:0<=x23)
 (r55:0<=x24)
 (r56:wdH x0 x29)
 (r57:0<=x5+x26)
 (r58:0<=x39+4*x4)
 (r59:whN x37 x23 x10 x4 x13 x3)
 (r60:zHm x23 x28 x10 x3)
 (r61:0<=x44)
 (r62:qbX x7 x26 x10 x4)
 (r63:qvm x7 x26 x10 x4)
 (r64:wmP x8 x37 x23 x27 x10 x4)
 (r65:wki x6 x37 x23 x5 x10 x4)
 (r66:wk9 x6 x37 x23 x5 x10 x4)
 (r67:wj1 x9 x37 x23 x44 x10 x4)
 (r68:wfS x6 x9 x8)
 (r69:wfS x8 x6 x9)
 (r70:wdf x11 x1)
 (r71:0<=x1+x11)
 (r72:zB4 x23 x4 x14 x1)
 (r73:zlb x11 x32 x1)
 (r74:qee x26 x27 x40 x11 x37 x15 x1)
 (r75:0<=(-1)*x4+x5+16*x16)
 (r76:zhS x7 x6 x17 x42)
 (r77:zru x7 x18 x8 x42 x9 x23 x44 x19)
 (r78:qDn x26 x27 x40 x11 x15 x1 x4 x5 x42)
 (r79:XhD x26 x27 x40 x11 x37 x15 x1 x4 x42)
 (r80:qyP x26 x27 x40 x37 x15 x1 x42)
 (r81:qYx x26 x27 x40 x11 x15 x1 x4 x42)
 (r82:FVx x26 x27 x40 x37 x15 x1 x4 x42)
 (r83:0<=33+21*x26+(-8)*x27+(-22)*x40+5*x37+16*x15+10*x1+(-12)*x4+13*x42)
 (r84:0<=(-1)*x4+x5+32*x20)
 (r85:0<=(-64)*x21+x2)
 (r86:woF x24 x22)
 (r87:wdH x40 x34)
 (r88:wdf x40 x34)
 (r89:zLx x38 x45 x4 x24 x5)
 (r90:0<=-3+(-8)*x26+4*x27+6*x40+(-4)*x11+(-1)*x37+(-6)*x15+(-6)*x1+5*x4+(-2)*x5+(-5)*x42+(-1)*x2)
 (r91:bZV x15)
 (r92:bZV x37)
 (r93:bZPL x35 x28 x10)
 (r94:bZV x21)
 (r95:woo x30 x13)
 (r96:wmN x14)
 (r97:wyk x44 x19)
 (r98:(0<=-4+x4+(-1)*x5+(-4)*x21+(-15)*x16\/0<=3+(-1)*x4+x5+4*x21+15*x16))
 (r99:bZa x0)
 (r100:bZa x12)
 (r101:bZV x11)
 (r102:qjE x15 x25 x37)
 (r103:wj2 x16)
 (r104:wgM x20)
 (r105:bZa x20)
 (r106:wj2 x22)
 (r107:bZa x21)
 (r108:(0<=-1+x12+(-1)*x26+x37+(-1)*x11+(-1)*x0+x23+(-1)*x4+(-1)*x42+(-1)*x8\/0<=(-1)*x12+x26+(-1)*x37+x11+x0+(-1)*x23+x4+x42+x8))
 (r109:zNj x17)
 (r110:zNj x12)
 (r111:zsL x20 x21)
 : False := by
 exact Gap74.uci (jYV x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45)
  (efAy (l jVic) (l (q VX4)) (l (q (jV4~wia~jVz))) (l (o (q Xg6) (q (jV0~wnS~jVu)))) (l (q (qTB~qdW))) (l (q (wgN~wt1~jVD~jVv))) (l (o (q (xsO~qz8)) (q (whJ~wsb~jVB~jV9)))) (l (q (wgG~jVD))) (l jVil) (l (o (q (whF~jVB)) jVim)) (l (o zgh xMx)) zpo (l (q (qon~wnS~jVI~jVB))) (l (o zNd (q (qUR~wia~jVN~jVD)))) (l jVin) (l (q (jVt~wnS~jVI~jVv))) (l (o zpw (q (jV1~wia~jVN~jV9)))) (l (q (qu9~wiI))) (l (q (jV1~wiA))) (l (q (jV5~jVU))) (l (q (jV5~jVf))) (l (o (q (jV3~jVR)) (q (jV3~jVp)))) (l (q (jVB~wiq))) (l (q (qkR~whX))) (l (q (zrb~zGB))) (l (q (xhA~wkN))) (l jVio) (l (q (qnb~woz~wj7))) (l jVsd) jVse (l (q (jVf~zGC))) zMw (l (o zRt (q (whp~wip)))) qHq wvA (l (q (jVB~jVv~zQu~wpe))) (l (q (VST~zhT~wlm))) (l (q (wia~whr~wk7))) (l (q (jXH~wmX))) zoO (l (q (jVz~zrw))) (l jVie) xr2 (l (q FgI)) wmc ws5 xrM (l (q (wfR~wf1~jVj))) (l (q (a (whr~wgh) (v 0)))) (l (q (xSJ~wpd))) (l (o (q (wia~jVz~jVN)) (q (wia~jVz~jVD~wi6)))) (l (q (jV4~jVB~wkl))) (l (q FM6)) (l (q (xRC~zh7))) wv8 wyf (l jVip) (l (q (a (v 5) jVV))) (l (q (wgW~wtN))) (l (q (a (a (a (whr~jVR~jVB) (v 4)) jVL) (v 3)))) (l (o ziO (q (zUP~jVB~wj3)))) qo9 (l (q (wmT~wi5~jVs~wgg~wtN))) (l (q (a (a (a (a (k 4) wiD) jVV) wfP) wur))) (l (q (wgA~wfR~wmX~jVm~wfP~wur))) (l (q (a (a (a (a (a (v 6) whr) wk7) jVE) jVB) wkl))) (l (q (a (a (a (jVQ~wfR~wmX) (v 5)) jVD) wi6))) (l (q (a (a (a (a (a (v 9) whr) jVR) wpz) jVB) (v 4)))) xNy xt6 xqE xsZ (l (q (a (a (a jVR (v 4)) jVK) (v 1)))) (l jVsf) (l (q (Frr~qMU~qQx~jhD~xAS~whX~wng))) (l (q (zq2~qT2))) (l (q (qyk~wjq~whZ))) (l (o (q (a (a VeA (v 8)) whZ)) (q (Fal~jVU~wpz~wj6~whZ)))) (l (q (a (a (a (a (a (a (a (a (m 12 jVV) qMU) (m (-10) wh6)) zsX) whX) wrt) wi6) (v 5)) zuL))) (l (q (a (a (a (a (a (a (a (a (a (k 21) (m 38 jVV)) (m (-21) jVX)) (m (-43) wh6)) jEh) (m 24 wfR)) (m 34 jVM)) zOS) xp6) (m 32 whZ)))) (l (q (jZx~wxt~xUS~wfR~whX~wph~zuL))) (l (q (FPd~Fej~qoC~whX~wng~wi6~zuL))) (l (q (a (a (a (a (a (a (a (a (k 2) jZx) qZO) Fej) jp9) zZI) zzg) wur) FIA))) (l (q (a (a (a (a (a (a (a (a (k 33) (m 21 jVV)) xw2) (m (-22) wh6)) VfI) xpi) qe2) xww) (m 13 whZ)))) jVsg (l jVsh) (l (q (jVp~zKW))) (l (q (wh6~whp))) (l (q (wkY~wf0))) (l (o jVsi (q (wgH~jVp~jVE)))) (l (q (a (a (a (a (a (a (a (a (a (wh7~xQo~quT) (m 6 wh6)) zwM) whr) (m (-6) jVM)) jlY) jik) wkw) (m (-5) whZ)) jVH))) zHa (l (o (q xVC) (q wfR))) (l (o jViq (q (xsO~jVu~jVB)))) xr4 jVir (l jY8) (l (o (q (FiU~jVi)) (q (woz~jVh)))) (l (o (q (a (Xdu~jVE~zRM) (m (-15) jVc))) (q (a (a (a xMu (v 5)) zYK) (m 15 jVc))))) zMV zh9 zh3 (l (o (q (qdh~jV9~wfR)) (q (jVM~jVv~whr)))) qTi (l VKx) qSO (l jVhF) qRh (l (o (q (zCP~jVs~wfR~jVJ~jVj~jVU~jVY~wjH~jVA)) (q (a (a (a (a (a (jVN~jVV~whr~jVG) (v 0)) jVR) (v 4)) whZ) (v 8))))) (l (o (q (a (k 21) jVg)) (q (qUc~jVT)))) (l VWn) (l jVsj))
  (d 69 (d 6 (d 32 (zgl 0x298570356d7934293f961400d203f8b450c140c89c00470a8535428704742179fab8827f9efffa5039950e8e722280ae3d7059f6d1b65e13382c996253738257d6592c368e7218624322703a22db5e4d3357f301e0436446078bc28382810d404472311533013b4b9818918809988786eae213fdbffc961280e3290e8f3888500ae6b8167ed8aecdac230b4ad3812bf7b68f088618d0b8920e88b608c8280c20517937d8185356d79df3b9bffd442f2a52f44c131fdd025887f74ecddf6eec9d1eec3b4ec296eed3b7e187242e2483e213fd998ffd703374323987cc0cfc3fe1e4e0672e5452c3f254c59171b98257c760607fc861494d89c0e88b6d78358c31941ff57018dc867ec0325c647207a14747e5132904e054605d58065f292d1ce22113b1b0bfdd1a54a26049441560a8046310b5fb0c8e41a40ab81114765d1c8848cd0d8840e5986bfe8041ac8445ac91409cecc8089899652cc75c7f668f114b333d99059eae1a835262403e24ff3318ffab80c6e4323cce6031f9fc1e7f2914fe0c002c8cadda604afb7f88614d4b88a0e88a4db61105d5e4d366ff8c19c166f45a0c9d65ef2d9acb623558fcdb94573b834948a1793ad39a0d56c0f788903ed8dff068ce058de459068a82a978e278846c24ff822b01a8a85eaa82a7e681aae6990214634342683e23bfcdf1d7fc0618e02c6390b47766ec058df3be0bdfc89113be535230476760707e9a1353e304d30434869cd0d8b40e8cd095e3657fa98146e4520a556e2d1a8b422473c9bd02b440881c1743a9ca053588782f889fe7e31ff57018dc868f34b8fcfe0f5229106432f93cca090bb4c095f9e0f6213812604f2185343a2803a227657603048c0607de0dc6ffd4f02e37c8b9074560ad2f8e33c611d849ff832366481a05f5560acfcd81b4f10020c88859cd0d0a80f893fe7f18ffd5e038de43a3ce7380e3f9fe0fbf96459fe5998c1605ed3812bfb30cd3ec0b0c0b321a634362a03a26922824b) (d 97 ztW (d 91 zk3 (d 92 (uE 0xb046414061) (d 77 (d 9 (zgl 0x59635f0d5e1b1e5c3ffd7c0f17c5f43cfb306c9df32c7cb0fc9973fcaf2481245c9b3e2c1726805f2ecc1b5e5c7923e2c8ae8f8871f7bff60005d0a408e8aa0e6e06b8405d586848242e260624605d0051a806ad049e62638440472218434402b83a37882e693c3bffa93e03bc24f849f21de7edfc097887f283ec6fd1278c33312402489278c175096625cc02049f56fe04bd7d73809721249e1cb34383a03e26dfbd7fd8400b30b20a3a5560f3781d704059878e0d249148bd1260598026ea40ce3056fc80050093788694d0f0b40e88378ce209036fdebfec20059859051d2ab079bc0eb8202cc3c7069448bd1260598026ea40ce3056fc80050093788694d0f0b60e8de7bfd5881e87288089ea2c91382c883155093993813b01993813af2b7f2873a1382cbf93a78620d0b8a00f889ff71ffabc070bc2f21d1e749c070fcff07d5536c555bc8a1fc080c811128ef69c095feea914051fe21a6343c2c83a219) (d 68 (zgl 0x18d7c356578211e2c3ffa845f03c5f17d0f473c9df3fc731cc8b0fd7328cff25c820092328478b265c8b22cdf373d58b05c78240898b23133e23a8de0fe4dffe8388f03e23c47a1f473e45d3b93f01e03c9781f41e3dbd3bf88f3e2e4c68479b9f5e2e45c811020044c2c8babf8881ffbdff530183c1e43409bd26373b82d4ca64083d2a4b4583d9e077f5d62b13119362165343a2683a36578f07a90ffeaa08c0f14c5343cf910f485534bd1545505ca7554a936cfa92f1dd32e443d25d3a96e272be24effabc4b7fcf1b002bf29d0da38b2f4e37c7ef86f275e13878f94e55e0cd1995b3be16cdb95b2b64057e5b978b04a0f14d3d78f4e49c4f7c88209110f00e8de16c9cffa1c5304c5314d13478c915048f03c0f41d0f1e9d3db14c98b3e0853378df8220802262c89c9f88207fef7fd4c060f0790d026f498dcee0b53299020f4a81456af6781dff731192a216534362483a20de1826ffd42e26e949220c26a70489241d487825478ae41912d851094a8700f8823fef9ff21c2b81b43620d038c74ae01c2f9df05ea41482bab02e2bd9e3821bfdc811045621a734302883a21f) (d 93 (d 89 (zgl 0x17d7829fcac0418a118181536488c237005c762a0e3142214038d5b86ffc0380789b808fc2391b915ab3a1b80785b9db82da5b8f198800815b908fdfdba88fc6bab3903a3db90b7c0810c22d88c8df1629ff8142984f03294d18927516821301b45271669cfc5a4f6e9e0d49c5b38b4117d61a8242c2683e23ff7bfe42130183c1e43409bd22010b9dc16a6532bd2a0515abd9e077fdcc464a88594d0d8920e8820b) (d 99 (zgl 0xc828356d94033bdf0d5e2cbda8e19fff79fa67e549902e353808e83b8fde7f78696923884c5d87001c148e00b2f9ee3afd4e023944e7e3f838e4091f01c107087188828d0e8ec0f88297f8fc50ff9e0e3ec17a07464e5cbc1f8f3f03e4f3c0a171459e4fd1f81727ea1c8b8ffb1965c9c137382e8d1c43aa30288b00b8f8321e824443a03a389783e7383ffdbe8f92e2594eab8ae6b83e938825d84010961383e9e5afce65a3ce409f01104c18634342803f82cff5e2aff9e38018e5e8747397bc7e3ff0f93bc2c834b2bc1e4d73f86cee572b9018e665e70545c5d3de3d64b13fc87189110ce0e8837c357835dccfff79f4cf95248162c105aa0ec4144d82898d2b04c5b20010052220d773dc6bec105a944d1ca225112011010e221e934343383e243fdc1ff61800bf0b9068e9aae0f9be07a5e082a02785e21906058be5389625880bf0023ea603fbc168eb82e681209988718d108ce0e88a0d5b6500cef787e7786ffdee9b95601816408fb18ce7386e978845d840108e1787e9e3af823dae8f7902fc0441206218634382c03e21c0e5fd4786effb0f002570be41e8e9eabe0fe6fe07e91e07441647430e11e00e85e2fe50e25e604ae32d53c0d79c17a7c799d1350179e1887a0d110ee0e8821f) (d 95 zpt (d 13 (zgl 0x1798191a595a8559da189ac3fed44091222004e802408fd22187e9fe982a0050d3f4de17d7d28cb6f3fd10b1227fa8028a811c1ca0970fe18df2787748b49c0f10a159e10325321f83e768626b0ffaa4a044420023a003a74688424ba302a00cf840d14905c0f4a32ec6e18fd8b3f551ff53c50ffab3810c2ce167221a3d4c02a380b8d3cabe75f057ab8a80546032019e3c1563575b38d9d2a6fe2a21530724d0e8dc0ec833ccc42fc77fd71ff570185c2e435fb9acd60f659d82c3d14975ba80c62e371077c0bf7ec56407b2165343a2b83a9f9a7fd6affd8e0ac538a74566c0c69a1b1464dccb992f370e3cd01a1d320e81d9d39a73a674c9851efe98d34688d0d86a090f0ce0fb40db846f2ae22f7ae27f5c8a0fec802f42f48807ef410201c48031b92c43c407333c092bb051e2046056f46f4de82045793f0263153cf1e1e4ffebabdc1d9d4d6cc0001c9caee47f1743810138d88510d4a8700e317c29e51bfeae77fea3f01dd077611c71726bcecf211c4bf062d423327009c0e1c9df223d0f1bb6be3f55c157227089c209bf0ab82362374ff81ad3be787c174cff74107475107c8b1000baae1ff13231323518926f447d3d0f22c8338912ec873f893feb1923893fec4cc39f026c1609688e61621623e9ce21e6480483761ce2c68ed69f2629645e8ee618609e448448a4e01a8343e3603a5ff1e629ff4309a4d960097a06713158ac7ecf39048418792a057093f04b904ba02dc4924420e020ea4525a80614d0f0c00f09047fe0283f7f3831e0d27fd80d2718f863e40349c0208f20225cb065638013c731f8fce7eb1a31e01528544c79f8141f0558aaeb8fad8e004f1d26e8ec7985441530928d0f9160e30c7b2d11182060795653269106a6768626b15ffbf560a4100a014a0925000080b690b07c8ac558a048231cfe09f953568148a96d4fa7fb415b38a11f4a32add3fc8b4f3407f60285208f038d3e7c1a21e7e87bbd116c82845a42b5378790f5f8dff6661bc1ff630b85c45781bcd2e4b3583d0379d9a814215c06f335190476b1b9ec664b5582c84b8992894c145034631039afe7c4659d70bfe8e80b07a0f48580366e00c42038473695c6098300623c2b8cb471eaf55b80311e3c4feb983206c2e3f8cfe68e7af0dffd6dc0de01f00f91bd87e1af3cfa0bc45e2bf4d789ccc0c00610d86bc68ea0b30ba07d75e433119fff8c066406203306a40d00e40f090656667686217f9ba1059b211f987e910ba17488ba905e2182b1ad35a0adb2990020965149a1e9495d3162a4178436a1717490f087e20441218849c0d20de0e8ca3c885b3394fe77f711122513cc1c00e2781e02db738c1a4e931fe53061c5660e735a25f9f68ca34bc610513462c83dda320252b8145f09b8967faf157fcf1c00c72f43a39cbde3f1ff87c9de1641a595e0f4795cfe1b3b95cae406399979c1517174f78f592c4ff21c624443303a24f) (zgl 0x19195adffc3ad164b4181da67305b04760001dcaec7238c86072591ce271010106214535302183e25e69323c156a675a27f5bf923cccce0ffab80c2e1721a3cc36373f9fc1e871f980004719a39d6e24fc9991e6ea73010106212534422d03cbf15ff4da4ffa2e04c3b877112f04cfe78132ee73ce784f3ee03c44fd9e03c43fe4da3875ee6ac6781315e23bf8380733c479018859cd118e00fa9b00db99d6e4a48bf57f19ff2c042c2d053d4ac7947941d9a91138795389e02cad1dcfe4e4fa8a888b9ec3225fbeff5602161642bf66a6a0eca6606685cdc83116368e2f7fc3c26469e22063d3e17fd6fff5303c5314d0f3f3d051351a7376c788020214952536949d314cd322ccf2626efa5294884212128c859c90f8c20f9d6f628f4df6725fd2201022089047f0850030a2789e205b2163d8c8132a88a270850719fb22caf8996ebbf1bffaf3ff58e04e04e04e22ef04ec2613e73e8e9e99e29e64004029e19e01e41ed6e90e04e6de33e827fcce0ce640440866218834403703ea6c6e03675b44f0bf3ff8c7fcb010b0b414691f26b0f1ef071f746a49491ef532730b2b2695fe3e3ea2a2145243a28838a89326faff48c0aa1510aa15a382f35e09cc47d17320040e115c6b887d82a1c81102b81704c009b7e61912fafbfd5808585909dec14d41cc5e94cc0cd0b9b90622c6d0fc3c26469e2201be75bd8a3d37d9c97f4880408822411fc21400c88862788167192163d8c8132a88a270850bec8b2be265ba48fc56ffebbeffd4fb80fb820b820b88923c0fbb05d842f90179c27aa179884fc5978ae798dd00dd0a0f8597abcdba373820b9ab78c2fafacb82cb98dd10dd216588830d0f9160e6ffaf6ffddba5b9461028b102028e80225608945d304356400402ae20ce5033921c8ae21c21ca362c40804e2ce4044085621c8343a3503c7fe5ea8ff5b822888023c800301c74a64319c608adce245111fd25f44512f8618d4a88a0eea308c31ecb444608181e2f))))) (zgl 0x1918979bd7fc5268c881360d28b360d5d023244fbbb0625bd223a012334301b03f8f27bfde5ff0081d15a15885b1fac784f9cf827a951cf8951cf94f8b78b1a37ab9f81d0f046de546de0d060bfc0720d0d8c40e888334d028540819ae07)))) (zgl 0x1658d9579514a3ff5103a1c84620aac4ea4a2a9b09e94fd5be14535201803e21013e3dff980186811c21237058fc17040db1b8095b60848c94a0680e8c37821257f285222200e2a103040226788e94edbe10335241603e21018fb9ff5a080c22288e709a2e6e06476621f88081ab042c0176e38590d4b87c0e8de29fd460085026285f21881487c569ba26b7847bf888fef7fd640e030191d14714c8cce6093f884602340101a0951b4410dedd0216535302203a213)))))) (zgl 0x16d8595b0248178f605f9ffa70747230327db395cc0d3d1594517e8200a204e2144352a1c03d96273ef7fd8002514823c5a1cf835a404a38d385060f482032409400cd806ca137d2e24b8858cd0f09a0e8e209fee3fe8a030b85c868f34980c3e7f07aa954b7208fc0e1107884583769812bc21bd44a4f88614d0f0a40e8de2cdacda3ff50a08e26a48e436042c04530cb257230234b342c62c1620355b9608401622c8893df8827fdc7feaf01c6f21d1e74bc7f3fc1f524e71250721c091fc0512c491b06f69c095fef10b01127e21a6343a2b83a3783b02f9ff4c1a322049f5995c814e88813699e490a26212335281983e23e47bfde5ff462056856216c7e91e33e73e09ea5473e2548e3e2c62c643e23e8e7e0743c0537951fb188720d0c8b40e8cd5e2992bfb48888038a840c100899e77b6f840cd4804e0f89aa3898d78242bcce8fff408f0fa3e4599615856808f359d615b666501493a2acaa3d615bf944a894818634322683a0a39c47ffa8e07d0f90b3161302624719873015b54314028d23207798131fc527861cd0b0920f8c8e1404e7dc6ff61c81cc10338a6a12672602ec16526ab087e2c626247e27e479c024ca08d5e6222873de09603b478d2691abfdaa91e8aa91f098944a1290f98f81b3439880081e4b17190a9ea44995990910a88110888206a0d0e0ba0e40a7478dffdde9794e2594e07a2e3b9ee17b03dd8c031829e78e699fce079368380ec311622106218634382a039acea8e248a33)) (zgl 0x1b189bd799445b259fffb7f47f2530294c91052771c91c926d2c93ff2784883a842888ff257e1021c8352a2583e2c7fa1e6fc7fb628c43189c010028e688d244c1d0e3d520ac51e3f9abf58218735262183f28db6365626f5e0a8a51ffa881d0e42310d522351a928aa6c27a55f5678514d488660e3ff4e929137ff6c1d149c3d18083e6274292944493749f945e6ce14525281e03f28a3778e3731799bd3325323af8833efa42d651fff565239d0874080060f93d68558ec63b191f65b19e5047b450d812d50d813610e808fc9eb12497e1ea352e2e83e25e0f7fda89eff6f4af8bd0f62800602f36e8984d89b21a46ccf510330610c57d5b9065b861cd4b8980f91bccbfd0c8fc213038997fb654650cb1381383c111425c167167226267339b20c8c8a0c88c91f059e2777f3bc7ff411f84228ffede591787c4e04051c51427139088e679a0582212cac59e16535302203f288a23))
  ⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨r15,r16⟩⟩,⟨⟨r17,r18⟩,⟨r19,r20⟩⟩⟩,⟨⟨r21,⟨r22,r23⟩⟩,⟨⟨r24,r25⟩,⟨r26,r27⟩⟩⟩⟩⟩,⟨⟨⟨⟨r28,⟨r29,r30⟩⟩,⟨⟨r31,r32⟩,⟨r33,r34⟩⟩⟩,⟨⟨r35,⟨r36,r37⟩⟩,⟨⟨r38,r39⟩,⟨r40,r41⟩⟩⟩⟩,⟨⟨⟨r42,⟨r43,r44⟩⟩,⟨⟨r45,r46⟩,⟨r47,r48⟩⟩⟩,⟨⟨r49,⟨r50,r51⟩⟩,⟨⟨r52,r53⟩,⟨r54,r55⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r56,⟨r57,r58⟩⟩,⟨⟨r59,r60⟩,⟨r61,r62⟩⟩⟩,⟨⟨r63,⟨r64,r65⟩⟩,⟨⟨r66,r67⟩,⟨r68,r69⟩⟩⟩⟩,⟨⟨⟨r70,⟨r71,r72⟩⟩,⟨⟨r73,r74⟩,⟨r75,r76⟩⟩⟩,⟨⟨r77,⟨r78,r79⟩⟩,⟨⟨r80,r81⟩,⟨r82,r83⟩⟩⟩⟩⟩,⟨⟨⟨⟨r84,⟨r85,r86⟩⟩,⟨⟨r87,r88⟩,⟨r89,r90⟩⟩⟩,⟨⟨r91,⟨r92,r93⟩⟩,⟨⟨r94,r95⟩,⟨r96,r97⟩⟩⟩⟩,⟨⟨⟨r98,⟨r99,r100⟩⟩,⟨⟨r101,r102⟩,⟨r103,r104⟩⟩⟩,⟨⟨r105,⟨r106,r107⟩⟩,⟨⟨r108,r109⟩,⟨r110,r111⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKJ:=tree85 d (rL8 [zmQ,zEY,znt,zp4,zps,zud,zKU,zAG,zE0,zyT,zL3] zmQ).get (rL8 [(uA),((fun t=>jU (t%268435456) (t >>> 28))),(uUH),(uNB),(uRf),(uGw),(uUT),(uRP),(uBH),(uB),(uTF),(uA0),(uTT),(uQ3),(uSn),(uD3),(uGO),(uCd),(uCY),(uW2),(uFC),(uAF),(uAc),(uKY),(uTh),(uPf),(uKa),(s 6 7 8),(uAC),(uUv),(s 6 13 4),(uJ2),(uaw),(uLY)] (uA)).get (uA) 7 4 6
theorem uCkp {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43:ℤ}
 (r0:weu x27 x11)
 (r1:wdV x27 x11)
 (r2:0<=x31)
 (r3:wk6 x31 x27 x40)
 (r4:wdf x32 x11)
 (r5:wuj x32 x40 x27)
 (r6:wqZ x32 x11 x40 x27)
 (r7:0<=x33)
 (r8:wiO x33 x40 x11 x9)
 (r9:bZx x33 x40 x11 x9)
 (r10:weu x33 x21)
 (r11:wzr x34 x27)
 (r12:ze5 x34 x27 x9 x24)
 (r13:wyq x34 x27 x9 x24)
 (r14:wdH x35 x34)
 (r15:wye x35 x9 x34)
 (r16:0<=x36+x23+x5)
 (r17:woR x36 x43 x4 x23 x5)
 (r18:wqA x22 x28)
 (r19:zuX x29 x40 x11 x24)
 (r20:weu x29 x12)
 (r21:wdf x30 x22)
 (r22:wdf x30 x23)
 (r23:wfS x30 x22 x23)
 (r24:we7 x9 x13)
 (r25:web x9 x13)
 (r26:woy x4 x5 x14)
 (r27:we7 x23 x15)
 (r28:0<=x7+x6+(-2)*x16)
 (r29:wwQ x7 x6 x16)
 (r30:we7 x7 x17)
 (r31:web x7 x17)
 (r32:qVx x4 x5 x18)
 (r33:0<=63+(-1)*x4+x5+64*x19)
 (r34:wjT x23 x20)
 (r35:0<=x9)
 (r36:0<=1+x24)
 (r37:wnY x9 x24 x37 x42)
 (r38:wik x9 x24 x37 x42)
 (r39:weQ x40 x37 x22)
 (r40:wed x40 x37 x22)
 (r41:0<=x27)
 (r42:wdV x27 x40)
 (r43:wwq x11 x25)
 (r44:wyB x26 x31)
 (r45:0<=x42)
 (r46:wgY x42)
 (r47:0<=x0)
 (r48:0<=1+(-1)*x0)
 (r49:0<=x43)
 (r50:who x37 x10 x0)
 (r51:wiS x37 x10 x0)
 (r52:wed x3 x10 x23)
 (r53:zkw x40 x27 x11 x9 x4)
 (r54:whw x32 x9 x4)
 (r55:whN x37 x22 x9 x4 x21 x3)
 (r56:wdf x38 x35)
 (r57:wiF x38 x5)
 (r58:wkO x39 x36)
 (r59:0<=x22)
 (r60:0<=x23)
 (r61:wdf x42 x28)
 (r62:0<=x39)
 (r63:0<=3+x5+x25)
 (r64:0<=x38+4*x4)
 (r65:zeS x22 x27 x9 x3)
 (r66:wnn x7 x25 x9 x4)
 (r67:wqo x7 x25 x9 x4)
 (r68:wmP x8 x37 x22 x26 x9 x4)
 (r69:wki x6 x37 x22 x5 x9 x4)
 (r70:wk9 x6 x37 x22 x5 x9 x4)
 (r71:wjW x8 x7)
 (r72:wdf x10 x1)
 (r73:0<=x1+x10)
 (r74:0<=1+(-1)*x22+x4+x12+x1)
 (r75:zlb x10 x30 x1)
 (r76:0<=28+6*x25+(-4)*x26+(-2)*x39+11*x10+(-4)*x37+2*x13+3*x1)
 (r77:wsp x4 x5 x14)
 (r78:wdV x23 x15)
 (r79:zhS x7 x6 x16 x41)
 (r80:xpU x25 x26 x39 x10 x37 x1 x4 x41)
 (r81:Vc2 x25 x26 x39 x10 x37 x13 x1 x4 x41)
 (r82:0<=18+5*x25+(-2)*x26+(-4)*x39+x37+2*x13+2*x1+2*x41)
 (r83:0<=25+7*x25+(-3)*x26+(-6)*x39+3*x10+2*x13+3*x1+(-2)*x4+2*x41)
 (r84:0<=20+5*x25+(-3)*x26+(-6)*x39+3*x37+8*x13+6*x1+(-4)*x4+4*x41)
 (r85:0<=70+21*x25+(-8)*x26+(-22)*x39+5*x37+16*x13+10*x1+(-12)*x4+13*x41)
 (r86:0<=(-1)*x4+x5+32*x18)
 (r87:0<=(-64)*x19+x2)
 (r88:woF x23 x20)
 (r89:0<=-37+(-8)*x25+4*x26+6*x39+(-4)*x10+(-1)*x37+(-6)*x13+(-6)*x1+5*x4+(-2)*x5+(-5)*x41+(-1)*x2)
 (r90:bZV x13)
 (r91:wyk x22 x10)
 (r92:zhZ x13 x37)
 (r93:bZa x11)
 (r94:woo x33 x21)
 (r95:(0<=-8+x4+(-1)*x5+(-1)*x19+(-7)*x14\/0<=7+(-1)*x4+x5+x19+7*x14))
 (r96:wgM x18)
 (r97:bZa x18)
 (r98:FCl x30 x22 x23 x15)
 (r99:bZV x19)
 (r100:zsL x18 x19)
 (r101:bZa x12)
 (r102:wj2 x20)
 (r103:qoD x17)
 (r104:wn7 x7 x17)
 (r105:zvb x7 x16 x17)
 : False := by
 exact Gap74.uci (jYW x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43)
  (efAs (l (q (zMY~wf1))) (l (q (jVm~wgh))) zjZ (l (o zpw (q (jV1~wvm~wkY)))) (l (q (jV5~jVG))) (l (q (jV5~wh6~jVm))) (l (o (q (jV3~jVJ)) (q (jV3~wkY~jVX)))) zgQ (l (q (a (jV0~wkY~jVG) (v 9)))) (l (o zuZ (q (jV4~wh6~jVJ~jVC)))) (l (q (zTL~wlH))) (l (q (XhO~qMU))) (l (q (XdB~wxt~jVC~jVf))) (l (o (q (VxV~quT)) (q (a (a (VII~wvm) (v 9)) jVp)))) (l jsK) (l jVsk) (l (q (a (wgG~jVU) (v 5)))) (l (o (q (whF~wpe~jVY)) (q (VZB~jVE)))) (l XeQ) (l (o zsT (q (xMT~wh6~jVJ~jVp)))) (l jVit) (l (q (jVy~jVO))) (l (q (jVy~jVU))) (l (o (q jPt) (q Fep))) jPl xT6 XdF (l (q (jVU~wiq))) (l (q (qyk~wjk))) (l (q (xhA~wiR))) (l (q (a (v 7) wjq))) (l jVid) (l (q (a zrb (m (-32) jVZ)))) (l (q (a Xcs (m 64 jVh)))) (l (q (jVU~zMt))) zpv (l (q qgE)) (l (q (jO2~zQu~wjH))) (l (q (jVC~jVp~zhT~whZ))) (l (q (wh6~whr~wlj))) (l (q (VqT~woi))) zfE (l (q (jVm~qtR))) (l (q (xEa~jVv))) (l (q (jnU~jVt))) qCw VAT wmc ws5 xr2 (l (q jViu)) (l jViv) (l (q (jVP~jVB~wmX))) (l (o (q (wh6~jVm~jVJ)) (q (FgW~jVm~jVC~wi6)))) (l (q (a (a jrk (v 9)) wkl))) (l (q (a (a (a (a (whr~jVb) (v 9)) (v 4)) jVW) (v 3)))) (l (q VWi)) (l (q (jHS~zh7))) (l (o xh9 (q FM6))) zcZ wv8 (l (q (wjH~jVu))) qyN (l (q (jl4~jVv))) (l (q (wgH~wtN))) (l (o zrf jViw)) (l (q (wi5~jV9~jV6~wtN))) (l (q (wiD~jVv~wgb~wur))) (l (q (wgA~wfR~woi~jVs~wgb~wur))) (l (q (a (a (a (a (a (v 6) whr) wlj) jVE) (v 9)) wkl))) (l (q (a (a (a (jVQ~wfR~woi) (v 5)) jVC) wi6))) jDI qDv qgC (l (q (a (a (a qEW (v 4)) jVI) (v 1)))) (l jVsl) (l (q (a (a (a (a (a (a (a (k 28) (m 6 jVv)) qeO) zYA) zNB) xAS) whA) wng))) VSj (l (q (jVR~whX))) (l jVsC) (l (q (a (a (a (a (a (a (a (a zF8 (m 7 jVv)) qKo) xqK) jVD) zhT) wng) wi6) zrw))) (l (q (a (a (a (a (a (a (a (a (a (k 130) (m 38 jVv)) (m (-21) jVV)) VXf) qVF) (m 24 wfR)) jYq) zOS) xp6) (m 32 wia)))) (l (q (zC5~jM8~wuu~xN0~wfR~whA~wph~zrw))) (l (q (a (a (a (a (a (a (a (a (k 25) (m 7 jVv)) qKo) xqK) qtk) whA) wng) wi6) zrw))) (l (q (a (a (a (a (a (a (a (a (k 20) jM8) qKo) xqK) jp9) zJp) zzg) wur) ViE))) (l (q (a (a (a (a (a (a (a (a (k 70) (m 21 jVv)) xQo) (m (-22) wgW)) VfI) xqx) qe2) xww) (m 13 wia)))) (l (q (a zq2 (m 32 jVZ)))) (l (q (a (m (-64) jVh) (v 2)))) (l (q (jVR~zMn))) (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-37)) xaj) qpt) (m 6 wgW)) zBi) whr) (m (-6) jVL)) jlY) jik) wkw) (m (-5) wia)) jVH))) zh8 (l (o (q (zzp~jVD)) (q (jVO~jVB)))) (l (o (q (zM5~whr)) (q (jVk~wfR)))) zHD (l (o (q (qin~jVW)) (q (jV0~jVx)))) (l (o (q (a (a (a (a wrF (v 4)) jVE) jVi) (m (-7) jVK))) (q (a (FrL~jVh) (m 7 jVK))))) xzV qTd (l (o (q (jPt~jVR~jVM)) (q (qUR~jVO~jVU~jVo)))) qHc (l (o (q (jPi~wj6)) (q (zXQ~wj7)))) zh9 (l VTn) (l jVp1) (l jVsF) (l (o (q (zQS~jVr~jVg)) (q (jVF~jVc~jVT)))))
  (d 3 (bKJ 0x5a64630bf21fc8c90994c04404111e4070af65b03cd0190d2e690c859898886e0f141b649590180e07) (d 90 (uA 0xb64959) (d 92 (d 18 (d 93 (jU 4231946 0xfbb06e0404339dc41d) (d 23 (bKJ 0x1918cd41985943c346c1133a66110e09c3f7e45801001a1d5fc9508c286c01732608148a7c3126099adec688762f1fe9ffe980c467f32081416af349a2ce687100acca0b2594d5645028cdbce2210a29a1a11c1fb7c5b0fe52ff98c81806dc0360602d05a389106a480912f0267e0cef9b338e42d128059c059cb30666484927831322187343e3283ecffbb7fdbcfc1664b33fc1a1ec50603f575b93cfc0d806c5b1a337c7d463c1f1b1ac0d7065c283e07c03e3c6c2362737c81e43d4486c6c07a3f947fccc8110581014c54f0cf20a90041262390e608a63c9fc242a26059f90242782616634322603cafea9ffe460544a88553e71d7d8acc0984057ccf29e69ce3a62204e68fa811f7f311df8bf04e47c038e686457078f3a660d1a459d8035fb8ffb43a040cc08616514105f0b29f118944d06843a8598908a7d06145352a2083f421008702fe2f01ff7bff6f01c470fda74bd9047bcd523c8f37c2e0985742c2f49d7ef57549f1b842cc68705507e9123c345fac002d9ab6811a08246140d83c6781df24feb7ff76048927f89f68ec9069cec04010831ce2589ce7da5e1d8da198e2a1df7b110444f9cc54138a03fa7ff480889fc900102abca4a29ca1888aa29294aaacb7998490d0b8760f2be0a0dfd5ff952680570d2598422852b84b4f80f0b86d150e07e928a4002b80af2ed31183e6202ff537fd140588b1fbb2000481895eca454ae26c8d9ab35695ca093b54a9f5662185c6bfa87fefcd44d441407d0fcd1d7e454b00b0a3c63ca3cd1cd1d150b648fd03423cfcb17d1cc390685c5307aff47f3f4d04c003f87a2f04d3a20bc0b8fa284515f1342a7d34848c94b0760f7dff608df45f49488145a4c74bff6476609e1094504a2e001c0874aed286e076876628016210d41a961481ecfc7ffd1ea009940990c132c801e29782326a47e906c606c47ee124295802e5a7ee7121a6252a2683c9c7f938ff2e0a1b1f3899c40271d42c92c0193cda3511b4ae3221904e8637e6ddc4144a404907822d) (bKJ 0x1d1aa0b1b0b3088330322fff6fffebf1bf03f19901c308ed0d01d93c74427f4f6e03b0bf2bf10e16e05040e10e608ee2f83ba7db854043506a685f0782b7d0ffa7ffb70188c3ed33ba1ee652994c602f0f81492101802802de4d421cccee57293c7e2165353a2903e7e9ffc7bc0711cfe73bd3d91fd2f44c330348d1285f5284a0102749d45fdbd5cb02c5f11444a1feff3b7fcfc0688d3f8a4241aaf9d47e80cc2ae8d08f02a014cd09a03c5b4a2aeb50ab8d6ce3c4a8861cd0d0ac0f33d57f24fe0494190511cc4103413d43a27a82a10281a8be4282c53ea30a29a961041ed2fec3bf1e082c7e91d2008754741e7f92420627962f604c027046ffcee1c825202103f22e7f973fcbca542c2e4ae45cc3c680225ee880904ae26426134a1bbdddc3924a40410782a86634132ae4103fc40ffa0b64348928408c08020781e31245a442973403414524513429b4341346895b9a30720d4b0a40f06088b231bdf8f7ff081d0009a904d41e42e218c893c40845a3291f981100d6d06b6440f3060820443065469fe63a84551b9097f1d1ff9e4089020084b65e921a40712c4af958e42390999a012b028227a05200a0828c869970c298642ae66909e23c88828d0d0d40f07088fe9d4083f07d5e89d264c20ac871620f231c310011d0b81f58f05601fcd9a428648704607e463367f9d9fec2668d52d91d9006cf06c704918878ae4a3f6a2a92a916a2fd46a16a6c15bb530720d4a8a00f6cff1b3fe84cd1aa5b23b200d9e0d8e092310f15c947ed45525522d45fa8d42d4d82b76a60e41a951401e0ab058cd471fe8e11d8711715091f921c2d827f1a61a408849049c08408fe057e59f0230221a835262403d9c85cff973fe5ebb51885ccae62e70f13c0466234472448ec4d3b574de23770f5128f1081e0aa35))) (uBH 0x2f3642ad2b2)) (d 58 (bKJ 0x31a3b8ff4708ec388b8a848fc90e16c0c0920271a61b049049a00409a01c0afcb3d0060443506a544b07e4411742ee7e3ffe8f5004ca04c860996401b147a9e2f02c82326a560d8c0d88f60621ec1380cec1c4869894b8a00f0720efe77f23e87170ea301001b21278ad883b1dc28a4c382c07820d) (d 94 (uB 0x54d0487) (d 17 (d 99 (d 100 zmQ zEY) (uTF 0xff6d4f81227e50220a8cc9ca39266140b395f2dcca9)) (d 9 (bKJ 0xd65135d0f3563103ffecd79c0f8c0f917990538be790b390efa7e01a8870087121d8d6d956d9a1d826bb21db3e7b78870a1d89961fa1d98930d0b8d00fc87f7fc717ff45598df11be1fdcc93920f2066294d7eff8baf1c6e450c8a19f85f1100272cc94b20f328684a40948e376142028542f883e11159a1c1d41e0e46313f1aff4115fc7e04421f853dc1645028ac215e82bdd80197295d49ea1527d841648594d0b8940f2117e7d7fe70d886c0108a78148fc40993dd390a6be3da1ed090a875463a84210f63d01367e0f21498f607b3da121490a9c752c09105121c1c01e0dc91e006002400101011c482c0f87f84f404f4040810411e8e46313f9aff6d55f9fc124c93e1a707596aacf857e0af9f68341695502b817c0603f6934861890b8960ff856fc97fdb1e59814450ac3c52408193ebd91800f880dc2810013340be0370a4410d392171281e08f69651735646366135c5fd2678f00200343a918a52264813ec2994271109f2ceb93ac68830c0ce87e0f23a793ff04b391e80c060340144ea9164a4c84b2a012dfb42062478a2046727399f8975a30112d0eafff133ffd6e4ae2ae0057f6c65de4427c29e03a76041f4020f4020f23a43a02821e2923062288fde7ba7e041f628028306106a1e6208343a3883c1c27dfbfdf249b229ba79b25c008157ae5124f84522017792aa7040f0840853290091921e1181f918c90eb229fca163fd4f21228322810b000d061c63726472a4b924486cf189f12132432392184a7a7c90c090c8e24c35282f83c9cff233fe9d799f47e4fc0139cf3f57e87c7cf9f202036764c80f9d2015e55c5793746e6d5d5df8faf3e03e7480900faf3e56441048746d0783904d8d69e5b9f87fe68924da0522805b74f8d359b5938d22910a25108170c25508285d6032e47d68b4c6fa2bae6f212623442f03c7f6ff38dffe76d65b5803fb73e4bafd685d901247bc0c29d01b9740c81eb36acd9f31e5171ebe3df29bfd63e77939222489032073c558156566859a5cc7949044d648748707a20e463066166601a6a17f6ffca2a022602728a6cc45f828350a002336460267a8d086a7f24fee3f7c352c3fb21fbe6003f70c0b828030584cd47ff2f0b4103c103be7221c7b09b903fc745161f0b37022a41393392e6435048746a07d9b4475fc91f9fb42d0102900c76104289d87f449a268d10d4e33552c5111e89223a88598d4c8980fc5ed1a39bfe8fd30cd8e6d46638b23a8a34f16dab23990b645b232982dce8847c5a9e4c12614d00d44a627110f49a9917c1e253884dfe76dff9c6fc8df80426e7927a41f40ce529d38151cab3016746c8150287450e7c2fc91593975683e3ca1cfe8d902a2054850c0a1970bf1e24c24383f03c1c8c66ac2ca26cc2ec01c4fcf96fea54a55710f10258d5813c785b98b212abc2f2be9536d0951225221eb603544a5616e5335895b780835935b0f0e4921b1a41f2b84e3f7c9e01001b83eafc4e93262888602e88e49385cf8c9309b5bb3487477f5fa3bfeb7fef8ec07af0766c6e1764d7efc2e0e00e03ee42539f726746744705755b1e5f1f334bb1eb3265f05f2172702704fb0105c8793238f0e492211ec1e8e66760254281fdb57fea0468103545f50178ff3221849557085b9eec8b1c4c719d80281094aff9a26eee508142876187a8d0b8be0f8cf805e1403f77fd300100c644548133345612133171b55201d303f56f330f0dedc0be2c4ff3bfeb01113f94b3f62d4b030320fc9919b8412ad8e868cafd898998460238e62499ebf2c9ff77fc15c99815e18d98b13b4381002ba17c0aedab460d0373e0deb0fb278301e1dcf1334602884a785707881fd4cfcdc7100c01304c39888b2204ed0bd12442660982f88de60869c94887c0f17e43fa318999811021238248e238106d81b47b40d1c47e2021369510b292940fc1fcf26fcff3a3ff389e44f1f98f0fd21e82f1e67a39c98485eb33599ac8489c6740f81cc9ce4672339339cbee3c7f3f359090848bc1f220a243a3903c1c824c6efca9fd1b118ce3038844391c17125020618f844b044a3e282608a4208279048421240101f8a4990d3929a1581e6cfe65ff3642834868d940e00d16a050f211f2836a6f4de9286b2d0f281fbd2507e1c825282503ed11a4681100844740208142f825f) (d 101 (d 65 (bKJ 0x690663616660640d520fdabfe806002853024c205106a0b4948b65f2c8b3140b314da46825678a2588598d4c0940f07a48f57f5bfb1010880cce688b908e4291351389c6b0a8304483089b99e2aea258d4444538bfd24fd29fcdaff3680a0093c0a0802adb398dfa738962339639639fa583290ba2d92d0df8b1abb3b31831aa58cb88620d0e8ca0f847b45fe479fcfe8a34503c8a900762091042345734688211c8d95e804c6263190838c78336820211dfd008843c610f49a991901e25ffe255006203709b05d85e513395925408829511b10d881e01f23134ccc2660b795bb3847005b10b003c4f621e903363083f18948ed36ff47c350a6d1a6d1010314f19482256350419484a091b92239f990221f40887da2183469a219aaa24a42fcfcc910c621c44986a607007dd647bfc71ff0d83a3122243da8704240ccbb1b2c62bc7391b03c26d4229b108211909997cee6c8f3069c0cd8a80f05ff886f7cf2401442186cff8fe1002410c42446a4c2907e361670f660d08f9e2ffb07fbe592d164cb5f199cfcc2626ba5d120b1e9a24011e7820e811e164cb4731028da8be5f1e593c869890e8be0f8ec0c86bf71ff68740819810c2ca29a022482888595f8944ce750b312c70a29a930f01e090b905fc023e2310bfd46ff63014450046f3a91a02166f478c090250b22cd710224825f632944147bf1892249ca329ae2908698d100d40fd231c2fe5a5ffa3bc0e471f9c4ed208fc8c1f2300c88d2778da09033a85e1f50b8bef4711d3e3f1df4ff9288077084888bee6c7e3b43b2848487c80245e0888df2027a83221f25cbbf3c47fecb7fe2f8f37823923a139363975f97bba35f8c08c082fa2f9f5391d917939a204b7a05df18ebd7e7740708704be5d4e45e441248787307b5660f0d7ffff380049c22209a1e046840914583c0f19e077d27f9b7fdd812249fe2ddab201de434e7602008418e712c4e73ed2f0ec6d0cc715fec441113e731504e5fa1ff3dffae03119fcdaec0be7e9707038813ccca66f2385d30171077535fb8b97de616534342683d7fad7f2b7fda00bf0d12c9532ed78864c5cbb1f83b08ca3398f5454962a90a65d9d0756613842cc06705307e0642ebf737fd790ba1ba01e00231b11c6d8dc42ad12623d18883e841f70e03243693c38b5886a0d8a09c0f0499fd067f750026481320c42c406158b104646a47f441b140d8bdc12214ae033f71c4434c6a544c079afeb9fbfa3a1c36061fc2e24f811560a70299f11a6fc271771311f1208e859490a8860f1abffdeb228a87016c514be8fd15410911a8f0941e33) (bKJ 0xba1af15a0c1830e042039be3d8d85985d911d80a70bffdbfffafc6fc0fc5ec0f4c2a742234e5ba4dc813fafdf95f98d01a98d1eea854f9e3426a22735d6f0a03fbdfd84243902221ed26a0aff6cc4c6e1e6e82dc9510c856edbdc7c424868644507eafce27e7fab1134c3105880c4016181c51e7ab38192045024c404b95c50f4287b40840cd028357c47a8d5f3e8118188becf0738334b03206a907ed5ff4030014298126102880511a66cbe591662816629b48d04ab4a7c512c42cc6a604a07823a48f111bfadfd8808440667244dcc1489848a4535854064536044dccf157092c6a22229f023b21afdc7fda1d020660430b28a083892102cafc4a2673a8598908afc28a6a4c3c0782b7d27274ffafde09c939fc71f1609c9d809fe9f2860ec860e9f780e01c3ddc3ba7766f649c539b718e5c22f5fbc8710e6e1a8243c3483cbfd05fe023f11c85ffa37fae8e02c858046ed9d9347277e57d1a380000052d0ba171e5e624f1974727f6bd1c801001e9652c25a2f24a43904884740795e05f162ffc770313214b4b60ae3d8202087e9c9ce4d52c2cc5716bf62828c2f8f1910bc8490d0f0a00f6a19e077d27f9b7fdd812249fe27da3b241a73b0100420c738962739f6978763686638a877dec441113e731504f81902ebf737fd790ba1ba01e00231b51b2f855a24c8f46220fa107dc380c90da1cdd3f0e2d621a835282783c147e8ffa9ff6e031184da6775ff805f623c180c413ccca66f3ba88f9350bf447930993de3311298f1c5df7e1732ffb07ffe580fbc9647ae0abbc21f0ba05deba821f421f9e70701c07d08fffa29c16c10781577e3221fdf39384e21e07af448721a723423a03d1fabfe67fe382c0478591d367730beae81be5c040200be82f8592dee972996d42fdb88844570bbac428a067c5807976064135fb7bfd881d0009a904d41e42e218c89f32722e4040845a3293c8806b6835b6e4351b9278631028d3ee47508b2bf044d7f41efd881d0004d481350790b8863227cc9c8b9010208b4652791006b681adb721a8dc93c31881469f723a8438e6a6c6207e0645d7ee6ffaf217437403c004636a367464a22a241568932b883e841f66a0d666a7f374f9a8b5886a0d4b0a60f0499fd067f750026481320c42c40314fd2785e204646a5706c50362d80c4d82780a5a7d81c4434c6a5c5107ef3a5ffd8affe7822ef3f4bce9780457ea3fa0ff3fde923c837ab8e32e00c00189b23a64727176006c81babfef6e00c4019b893090b8d60fc81b84dff247fd38e4c9926009bcf3e91936e9c21022f878021f420010f8043d368d806478fae419066d18f367c087d084223e33971e5990f392211d01e0ccdc08440780c01849c48280f1a456cc1f17c4550f445020130c0641e3d8d6d49274121480405401cb77ff18017e703cf88064c49162dcffc40836a408710a19a940c01f6d8d4fff1867381e7c40326248b16e7fe21608340828850cd4a05c0f69d84c540b9080420415e47)) (bKJ 0x135d4117696306646166601135877ee7f65270b8082a019d8d688428bd5d6172b9b8286822809100d5b9140afee1b88910f16f0a03fbdfd84243902221ed27687b322929370f3422116e4a8866408086c7e424044e212912e0eeda35faa3f971ff5001af0a04080e4ec610f9d9021e420f3791b01e2257f98271e86703d9170887eef61a034879661aa2187033e3403fb5bfcfe4489a3580a22802ce9c68ea2a27a46448143a804411ae0f9b08eea04247d8cfc9228971904517f82e14ac71ffe1579471c638e477e20ae8bcac82ea055f470a20abc6af4472e78957c0112e50225cb70a05a44dc286594470a00459557e872e79385072f2226d35364083f21d7e35ff0c0804905000eadca1357c0ca600c00c2804e804efccf8d9a0dd181840c39c2d4c5c43086874530783858d911d99807aff747fda9cbd63eb0518d5c102619bd0d429e749252129c4333abd3c3d65eb3520284d486a150cdf429fcfa9054221c935343303e57ff547f939fe0392887f82891ca589c79cc926143885b723c91c82af07e47e698850c72562622211fd8f62302354c11110d4019e1a01f08300141f81000c006bde77f31a878c08247c804b1c11c1c28a382007e2644763695a7ee3f0ffcd136928c148a016dd3e34d66d64e348a4428944b05c30954b0117580cb91f361b31be8aeb9bc84988d10bc0fccd782f1ffe4e9f82440b727d9ea44127e9db72a55843f95a3426d73f1cd8b36fb973d0c907211a21381e3c06b2ffe13c8fe060301bccee692227d2ed32996814620ad3cd4971b1d0686ef0181a86a2125033c2883de7e37ff5434905000f2dca1357c0d25840ca805680564080580cc04698fe0f5181840cba8384ccc5c4308687c5907e33a37e2ff00bc0b5500203340a4c097262c825664d01540c34509d000351e12335362083c189e95fe24449d0e070009047061de8eb7264884604052424e0a39e1fb26b307c43009c40f88740c24c341e07a233)))))))))
  ⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨r16,⟨r17,r18⟩⟩⟩,⟨⟨r19,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,r25⟩⟩⟩⟩⟩,⟨⟨⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨r30,r31⟩⟩⟩,⟨⟨r32,⟨r33,r34⟩⟩,⟨⟨r35,r36⟩,⟨r37,r38⟩⟩⟩⟩,⟨⟨⟨r39,⟨r40,r41⟩⟩,⟨⟨r42,r43⟩,⟨r44,r45⟩⟩⟩,⟨⟨r46,⟨r47,r48⟩⟩,⟨⟨r49,r50⟩,⟨r51,r52⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r53,⟨r54,r55⟩⟩,⟨r56,⟨r57,r58⟩⟩⟩,⟨⟨r59,⟨r60,r61⟩⟩,⟨⟨r62,r63⟩,⟨r64,r65⟩⟩⟩⟩,⟨⟨⟨r66,⟨r67,r68⟩⟩,⟨r69,⟨r70,r71⟩⟩⟩,⟨⟨r72,⟨r73,r74⟩⟩,⟨⟨r75,r76⟩,⟨r77,r78⟩⟩⟩⟩⟩,⟨⟨⟨⟨r79,⟨r80,r81⟩⟩,⟨r82,⟨r83,r84⟩⟩⟩,⟨⟨r85,⟨r86,r87⟩⟩,⟨⟨r88,r89⟩,⟨r90,r91⟩⟩⟩⟩,⟨⟨⟨r92,⟨r93,r94⟩⟩,⟨⟨r95,r96⟩,⟨r97,r98⟩⟩⟩,⟨⟨r99,⟨r100,r101⟩⟩,⟨⟨r102,r103⟩,⟨r104,r105⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def VHW : RArray Formula := (efA8 (l (q (jVB~jVw~wgT))) (l (q (qkR~jVd~wgF))) (l (q (qzK~wir))) (l (q (jVw~whA))) zgQ (l (q (jV0~zdo~whZ))) (l (o zuZ (q (jV4~wuL~wjH)))) (l (q (whp~jVL))) (l (o (q (wf0~jVk)) (q (VZq~jVd)))) zBo (l (q (wgN~wjH~jVL~jVB))) (l (o zNv (q (whJ~whZ~jVk~jVD)))) (l (q (qTB~wk7))) (l (q (Vp0~qVq))) (l (q (wh9~wgG~zdo~jVD~jVV))) (l (o (q (XaC~qAV)) (q (FiV~wuL~jVB~jVs)))) (l (q (VQz~jVD))) (l jVix) (l (o (q (XmP~jVB)) (q Xl1))) (l (q (a (wgH~wps) (v 4)))) (l (q (a (wgH~jVv) (v 5)))) (l (o (q (wip~wtB~jVY)) (q (wip~jV9~jVE)))) jViy (l (o qyO zpw)) (l (q (jV5~jVf))) (l (q (jV5~jVv))) (l (o (q (jV3~jVp)) (q (jV3~jV9)))) (l (q (jVB~wiq))) (l (q (qkR~whX))) (l (q (zrb~zGB))) (l (q (jVv~wjq))) (l (q (zrb~wjS))) (l (q (xhA~wj7))) (l jVsd) jVse (l jViz) qHq (l (q qa0)) (l (q (jVD~jVs~zPE~woz))) (l (q (XnQ~woK))) (l (q (VHz~wpd))) znY (l (q (jVw~zuL))) (l (q (a (a (k 2) wir) jVX))) (l (q (jUU~jV0))) (l jVi0) wmc ws5 jpd (l (q (wgW~wf1~jVj))) (l (q (a (wjc~wgh) (v 0)))) (l (q (xSJ~zco))) (l (q (a (a (a (k 1) whp) jVB) wkl))) (l (q (a (a (a (wjc~jVp~jVB) (v 4)) jVU) (v 3)))) (l (q VqT)) (l (q (xJg~zh7))) (l jVsm) wyf wvA (l (q (wpz~jVa))) (l jVi1) (l (q (jVu~wiI~jVj))) (l (q (a (jVz~wiA) (v 0)))) xti (l (o (q zHs) (o (q zss) jVi2))) (l (o zsT jVi2)) (l (q (jl4~jVX))) (l (q (wh6~wtN))) (l (o zgh (q (jVw~jVB~wj3)))) xrM (l (q (wi5~jVm~wgg~wtN))) (l (q (wiD~jVX~wfP~wur))) (l (q (wf8~wjc~woK~jVu~wgg~wtN))) (l (q (wgA~wgW~wpd~jVz~wfP~wur))) (l (q (a (a (a (a (a (v 6) wjc) woK) jVE) jVB) wkl))) (l (q (a (a (a (jVQ~wgW~wpd) (v 5)) jVD) wi6))) (l (q (a (a (a (a (a (v 9) wjc) jVp) wok) jVB) (v 4)))) xDb jDI xt6 (l (o zf5 jeR)) xqE xsZ (l jVsf) (l (q (jVsn~qmx~jhD~xN0~whX~wng))) (l (q (zq2~qT2))) (l (q (jV9~wkN))) (l (q (zq2~wkZ))) (l (q (qyk~wj6~wlm))) (l (q (jVso~jLm~jVJ~zPE~wng~wi6~qpv))) (l (q (a (a (a (a (a (a (a jVsp (m (-10) wia)) zsX) whX) wrt) wi6) (v 5)) qpv))) (l (q (a (a (a (a (a (a (a jVsq (m (-43) wia)) jEh) (m 24 wgW)) (m 34 jVM)) zOS) xp6) (m 32 wlm)))) (l (q (zpe~Vk9~wt1~xYx~wgW~whX~wph~qpv))) (l (q (a (a (a (a (a (a (a (a (k 19) Vk9) qTJ) jLm) (m 3 wgW)) zZI) zzg) wur) FVP))) (l (q (a (a (a (a (a (a (a (a (k 57) (m 21 jVX)) VKf) (m (-22) wia)) (m 5 wgW)) xpi) qe2) xww) (m 13 wlm)))) jVsg (l jVsh) (l jVi3) (l (q (a (a (a (a (a (a (a (a (a (qz1~xw2~qz8) (m 6 wia)) zwM) wjc) (m (-6) jVM)) jlY) jik) wkw) (m (-5) wlm)) jVH))) xGA (l (o (q (jV2~wjc)) (q wgW))) (l (o (q (zHs~jVd~jVI~jVs)) (q (jVB~jVw~jVN~jVV)))) zh3 (l (o (q (zPA~jVi)) (q (jVQ~jVh)))) (l (o (q (xjB~jVo~wjc)) (q (qkR~jVM~wgW)))) qTd xr4 (l jVsj) (l (o xra ziO)) (l jVsr) qza (l jVhF) (l (o (q (jVD~jVd~jVI~jVk)) (q (zss~jVw~jVN~jVL)))) (l (o (q (jVD~jVd~jVI~wjH)) (q (zss~jVw~jVN~whZ)))) (l (o (q (a (a (a (k 9) jVw) (v 0)) jVK)) (q (zr0~jVd~jVj~jVq)))) (l (o (q (zG4~jVi)) (q (zVA~jVh)))) (l (o (q (a (a (a (a (a (a (a (a (a (wpB~jVF) (v 6)) jVi) wjH) wjc) woK) zdo) zCy) jVD) wi6)) (q (a (a (a (a (a (a (a (a (a (a (k 4) (v 7)) jVQ) jVh) whZ) wgW) wpd) wuL) zh7) jVB) wkl)))) (l (o (q (wh7~jVi~qWA~jVd~jVm~jVD~wi6~jVE)) (q (a (XcV~zuL~jVw~jVX~jVB~wkl) (v 5))))) (l (o (q (qU4~jVi)) (q (a (k 34) jVh)))) zHa jVhO (l VKx))
private def bKK:=tree85 d (rL8 [ziR,zvY,zmF,zxa,zqi,zqq,wyM,zxK,wo5,wp7,zCE,zFt,zqU,zlk,zpz,zxq,zsP,zgK,zRE,zN1,zBR,zLC,zLS] ziR).get (rL8 [(uFB),((fun t=>jU (t%268435456) (t >>> 28))),(uJw),(uat),(uaO),(uT3),(uaM),(uX6),(uHr),(uB2),(uPc),(uK)] (uFB)).get (uFB) 7 5 4
private theorem uCo2 {c:Context} (h:known c (follow (follow VHW.get 6 false) 56 false)) : False :=
 Gap74.udq (d 64 ziR (d 64 (d 26 (d 18 (bKK 0xc89ad4b1ff758c2b184280a443a606110420752832a826dbd05880b14aeaba606cea4b15aea60f502121347eb1d32219da5a85999ac27f8d7fd87c6ff8ff02664d1c3a07c701f100f8bfb6638445b2e81d1e62cc415481c6740727ab51c7240710e53a07402a9c1a7343c350f3226db94e03fbdc24021c1e481026c301c1e573352ff80be7c3cec6c4d5c017c07efdc8cc81c403d7c893fdfcd3c97fd828868583e1fadbf97fe04f0912234dc979026e520f0487ec827714107895ea9c17baa1e1442432208f32267b33521ffe0dc35643f287943c8844960f2e85e9351590dc45601b27c9034c562ede8f900080573583c80272012c3d44a5c5d1fadff0ffb31313130725375b2b130b23111b4557800008fdcd5ce191f32246966b6a66211274ccf666927f13d41a3231f989dc3d7e9fc5fcf3f2bf67714142340da0210ccc27e592f8f6f8fa2588e5f50fc7f01f8e864bdbf02fc1c2c00d149c1f89f4a7528d4a152a2a4352a41008725d7e2fc9c7040874bb13e37f5f983d46a5c621fac3fc3fd86ca12241923694e890a4440d44ff66842ec376e103352a1a8f3227333b434b535ff2ae21e3b7f17f4131f8398b1e441f42c785b1083cfd6c7fd81d86ea4ea328d281284263f0f3273df625c3506a605e1e571e2e04f04f27723119fcc18eee6972574bf0f1f9c55ee3112ab89867e5f79f714f2a08c470e446890a41) (bKK 0x33b526954fe7eaa0aa842a884c438181ec25a84a954889605919f142c508de2f8e0cf37983d46a44491f99ac3d0427e35fdf26f8be021888e0a728e0388702a2b2f2250147d17459b148e527944523e6c1663432260f9f8d7f794cf89f0086111c0a654640c90701512cb944500a348490a4b0a47149e288523c961297c12d52652eb27f0ffd017844801344eaf1fd24cc7ecbec1020a14bed5ec91850cd4a8723cccd666a0903fd4aaa2408a4088251027945d19238255005d22550a5511d16061007e532bfd65339519556b88b0d490ac3f59b67f8db3fd83db6f6c8ed9006d9c0ae14f40194bd41a262f6c8775a1525efea0dd6b9c4566a404d1e652cf646a0fffac44f89f108238e01811d258cb19313c64fc530fc8afe01a673861cd4907c3f3359fe1fec8a122419236b4a890a4440d44c58ecd39c284e644851a25)) (d 15 (bKK 0x4d6a32ffdd970b2e118cb718c1608562a346534499787343992bb8d7718d9057ee3307a914808e3f58e99c82cccd6d4242e7b3fc6bfee6667f13f804cc267e075107e41c20ec2b02d9f8e80746cd266958cceabe2b1998c8c26683a21d23f640eaa2f3f7274cb524cc9ed43fee1224c9d5e4132c026909109a62cfdaf85fa6d5bf860b9beb3fc3fd91424483246d69512148881a89fecd295b8509cce76b6a5fe21ff76669e29e016206216de147ca30a361303b3f240243812812db3495f135b332422447092c24a86a0d0c8b43d9ff31ff93a5241906339b265c980665956af81e4f8f28859f2e4a3752bc597963ca2288d48525c34e4868551e646899ed0d6d497fe847e52c52cd7ceecc107e082f7386017ba5b16110bde2c0fcf40940955f766fcb8664a970d41a9614c7897fc4bfe67d52c52c25c99ceacc18788b8c56c38c90c4b478d3107e32bfab32455b5b86a0d4a89a3ccb1d0ced4197fd1dc7cb64ef277a02c846bc527beba149e14e5eb3e599f6e03703e935499354d9aa3c235e47fcf88c0d446a06abb0e5121919c798ffa5c274ec8320c7c98b9300ccb2ad5f03c9f0f28810f972513f397827e3ca25869c94a8923c6b10a33) (bKK 0x6566174f6a4dd6fff87ffdeb37e2fc3f806190749414f5acb59353d68f81e9bc490937d237ce70d39a94118799242cd2d4d69264aea0c8ffc0c8fcdb23964722a6805d5918c8f4642adc50e4d80e9a1850b704630a5eb7016e04ec8c3cdf44c6142dc2d88b094a8c63f584ff88ffbf188c009fa6d71fa7c1ea42d1cc263f0b890e6df1a94c309335a4c2664222ffcc30a6874501e666b51bffb2d36f16f11a5d050c8d168ba91680b09d204367b4fd357f417f40ddd4b5ff41835068504b1fa1ac21ff1cff95ea4c498021e01aaf59e57d2f82f528478fcf8945796284ca22f306b7cca1145f96626d732473b4353584ff8d7fe4af183407323fc4ff009cc274703d041fc83c20f3f2dc9b841d407536e16c731608016f6e036d31d487547c8005830e443946870701e64c7fe9784f12202d039073e4e5cbd4b95757e07c9f8f29565e4a49a82502e4c87567aff11e528a51930261e0a43904870601e446eb6a4910ffb9ff7930c980878196bcb9e2df26f8bcb282863cf865159617318bcf5e39b4ca3b2c70d38a17140799c6d69e1fe13abf022202d2966e4e466e42303fb2b901868e9101097a93512f9f32d30fa7922fe0babf0850200a539f4e0d9133f204d9314c83097a2604bcf524c4b78751cbf84eafc430402a81ec3e078da2c7e824718004bd2609790faa5c1c46a643c1e662a58237))) (bKK 0x49a1343da987fefd87161c467597cc1f1097f8b1a962d22a3986061a7cbec9103ae72f9a6e9e9108bc09123cbec1ea342a2c0fd6725fe725fe7dc94b928e4b004c4708050a9fc0f2a32bbe8ea92d654814403e7f03d4409ca9095202a43f116129316c799d432ffdd970b2e118cb718c1608562a3465344d979cc90196032d3719f341dc6364126588cb45c660f502141547eb55323d3da93ffcac553e29f11208b8dc06111dc958cac64b13b1a27c09a3f27813d0e4f03f9b80c3a4f27913cfe1c9352e2c0fb39da9ac4ff1aff93abfc7f8133268e1d1da1d03ac0e98b6aec5d03a30afd057ebc9733748e713dd13a47f2c285733acbff2bff5c98c8c017e18f5977ad95a027872b1e6567265ef011f46003e74e6467e1852432248f32375b50bfc87fcf813e813e164325b5828e763f20903c1b781b7b74789a63e993c8a423dc6c34c4a504b1f7fc5ff3f58ac2e02101c8c021263ea9f8955127234abe2c14535221b0f32466b530ffbb0c2c308ccb2f183c212fd16252c1a4483080c29978a444758e5e34da4c2b9798392084c4c1fad54ce81664674e6a0d7ff938e4d7c3af851b2ce6322820f0d371c67180e308e27053dbbd007a12c79c931b1e32d12f42d8f3082810a8b63f5a23fce5ff8173e8e92b92b804478423ee63c72a3a6ee69723c34ae264349c665721722e63d207d569c34bc666c3d24860601e673353584ff1aff93a21d3bfe3fc09993470e820fc083c041efeda883e5d03a3ea5d482c7fe713dd2f858f834e6858561e675863fc9ffe03be6ca6530063c987f61e317836970fec16513b64dd70b8bc3e01f81cc34c4a584a1e644cf6a6ffec916e2dc450943bc61042a2824e824ea49849e51239b03667a2864ef1b5279b4b861cd4a8983f335b8ff1c7fb9b3711710e32630052b130c1d829b29b24d39b4695bb4a3f1d89bf39c3506a50481e6448da85440404d56032fcf51ced6d45fe43fe938ba794f01640c859786de851f06de1b9a31f3b1f921241fb6b6cd58dd58ab0806e2ff8f924b0d4129816c7b3fe31ff2b84e818860067e4d572025cd6405f83c5f350aeb8a8819066d8361b9846fbcd44b8698d4c8a43cc8d224f))) h (by decide +kernel)
private def bKL:=tree85 d (rL8 [ziR,wp7,zRR,zgK,wyM,zpz,zxa,zRE,zFg,zCE,zsP,zqi,zqq,zxq,zLz,zN1,zXG,wo5,zxK,zIv,zFt,zBR,zLC,zmF,qjn,qxr,qij,qnj,qhG,zXW,qrA,zLS,qc1,zJB] ziR).get (rL8 [((fun t=>jU (t%268435456) (t >>> 28))),(uEm),(uRh),(uGN),(uPc),(uIO),(uIP),(uRf),(uKa),(uK),(uT5),(uIy),(uRz)] ((fun t=>jU (t%268435456) (t >>> 28)))).get ((fun t=>jU (t%268435456) (t >>> 28))) 7 6 4
private theorem uCo3 {c:Context} (h:known c (follow (follow VHW.get 6 false) 56 true)) : False :=
 Gap74.udq (d 64 ziR (d 64 (d 102 wp7 (d 26 (d 15 (d 18 (bKL 0x4e6a4aff9fa5629588642411c7c62601ba11f1b7686eb1a633b11c6001815f1f1a362dd8fc604b87a8d498a21f5b4ff8d3fe7ed3169869c0242ca3cb18b80ca1b0365a1948fb5019bdf2c6e9165b5c3926a48490e225c58559d3da85a9fd2350a566b5056a088e20364d9579f94100234304048d029538205b10515311a339f92fa4a3454af3f2c20b352c2f87d6c3f8bffd4d02210030f25400a249a408b53023d200e0053848014e6a685103d0e9e54401c00a7552381cfc44f30d29a21184388ea6b0e88eb177f16ffa4d0110400bbc4b1627a32038886a1e64481c1f8461f8a864b142511c07238a8481c1f928ee518698d0f8b81c466b531ffa0a1f18e2c7119ad0ccbe143021a2ec686843580021c7e120092bc287b2b8850f3f0925c3926a50520fac297f137fdfa4520052d1cc021b2965bf86040db000919024678ae311930188010dbd580048d71dc661c534322c07119ed6d42b2feab2c26cccac84ac8410c4c3400108d390ac80ff0a6cc559426cc15944898e6cd0a540ad1ef168652a2acad71061a9618c3affe53fff16458bedbb6e3908fd05fc08fe5e6f908fda0810d7bb16547340f76f9b2083b657767a331c472ec5911d50564597e5896b869c8d18e41c446750d1fe7da25a245605e271d0f2aa88a187c7c514c2215241a01a03ca66924e88088138e9194c2205251a12c3924a605c0fac647fe647fe7d91cb238c8f02a6805d59187990ab714393603a686142dc118c297adc05b813b230f37d131850b70b622c252a320711c6d62a2fcff7c430402a81f0f11fa1366e03406b13986b91ba4c11f42607c1ba1108a18ff60711a9e12c3ea093fee7a693149a038a0663404f21e4e287044b4487f1232017e0668719e9cf4224772030724d4a09e1c6d9fe36cff7eda6db22db21b66015c24f400ca4f50644c0f6c973ad05497bbd419d68fb69fb6adc4586a48560e22402631004112c068fa0c69ad4257fcfd2b14ac4321208e3e31300dd08f8dbb06eccdd634c676238c00302be3e346c5bb1f8c0970f51a941543eb0d3fe34ff9fb4c5a61a70090b28f2c62e03286c0d960cb33291f6a0337be58dd22cb6b8724d4989a1c44b35b5056dff16ff9fdb1b600b782c278f1195042009fb8688490aa60f2f7c469861b5c34e6a4c450e22553c27527e0320cf93265d4f17cbf17d0f27cdf2e2fed8d79284a46a4da9449e0324c78b2bc7ef049ecf17c142502976167243e3187252f03d11ea01c86a843310fcdfc843f04f15f9f9227894b1c00e01b1498a3096849129607a2353188a1cc84f04a5a122c210508109770d49a1e1d03ea082ff61406e0a305128abccc4800a030e97204efd4502e017168a6f32fbcccb821406c280c5148b85f79b07a4d4b0b81f58cff8cffb0efb662cc3380c1246d0c38774b9808297425f6866043bec3befe85830e6a4c470e221a124b) (bKL 0x55053da855ff7d6756356266b6e83a00f0d7597593a9f5902372c60de7e1c01c9f3263a7f6e6c62767e1c41c8f6e03aa1c834342f87d61a7e5ffdf108834418f407848c6e31040e222681a88cdcc3e80f1cb2191f52190c8cc06170c3121a14038897674e6a0affd3f4ae35c470204e0a0b3b7e67c0f88f5067c4b3aa8cc199d55c8bf40c5a554664cd1f230989f5850ff277fe9e4c390e00a1db4e6d797e4f383e498f8c5582e004de4e7590197630f4e9fbaf2e6f8be5390197a328c8fb8ee5c3ce487c6b0e23ada85fe21ff7e04f9027c1621896bef83e6f83e47a02ce130ec81b79605860dbd5dfd3406de585623aec1a634322b871c7f9b7fe9e4c390e00e3b69c9af26fc7a707d0b4b8cb05c7b49c815740abab87a74edd79737d272055e5c97236e1b970e3921e19c388cd6b6a1437fdfd0d8d0d884a107596bd1a0d03be2bbea9df2a9e86b11afea28682869afea7bbe1febd1af20f7c92fea2869286a3bbe03be28930d0c8e21c41f87ffbf00800083888533a1c06a61380820441b0d84c644f49f90c42b220d88c46474825430a6874520e22338da9343ff8d703119fcd061344a9134350136802014f798d34533589d344120a3cc06a201f1aff899c1f13e810fc0a883c8210585063698084109d92b2560e1a4c008a2841a4c2424851c4e4435144b97ff82dc00407e442bf904e020835848642210cca960c090c42b4b110888e902a8594d0d0901c34975b5127fdd26149901c2818c6814f3e4e14381126891e243202e063439a24e20183920844440e422229)) (bKL 0x65154d6a0f7f9fbd17a2308094c50a5c5aa593d8dd37b2264594bf30d7abf2b061cd4887c1ce4b283535893184fc6bfe14f0f8be021887e0aa2840109c1040ea40a028c2cd059a7cca22869628434a48a2291ea0294527e5c8fe32ff7620264ee2ee02220a222df9e8ce0ce91a4b25e05622260267e0b7661cbe3a9e08264268f9401c61221a8343830070d4511419ed43d39ce24d22ed4d635113109d4163ff0262f3a6c3a49ac7158e6c30011934d0098bca7a42b51fd8056134ccb980c7af49339ba3fae6579ba61059a951783eb1fff9effe013e98e47007fdb9cbce07204bd015f017f1f3f8fd5344f8178034e5e756fa9e000dd8d72fc0bd6ab547a8d4b871890f8d21c4750bb5afc43fbbcd314c02100426fbd1705d102389e2bc44010de595fc4479045f9582cc685c450e2213ac7ffc7bfea740c43003ff26a9806204b9ac80bf078be6d1349482e009f85c5a3fd21491cb5a4172692e1a635362c871119c6d624ced0d44fc6bf92a2bcb981f13e010c21f815107904209fb36380540a9c1282560ca9151388e0ced81c22a4551f70155165bf6ff1c7fe57431cc29fc09889801dbe6330c0470083f6323135d3f16029f2ba9e3603e49a4ba2053f1e3ceec00a7d2e92ea3b482688f987a0d0f8e81cb5efed03ee2de3d1f43d31cb54043d3879207a1c380bff211e22d8601830c5a0c5a213ec448b688f6f11087c22da60b1161884f830c06786d0e7bf7f48e0f09e03c60c8d221517f97c2f9f93ae2911642c9e22c4300043ec008025228d198186640e0a45595f10fc2eaf1120131880208960347ea1bfbf616115850affe8a0635290d0115afc1a353bdb0490d090641f584ff89ff3f4c5309c04128cc5bd1e4042673c8f244be6190af4582cc6a443b0e225243)) (bKL 0x120f6515676a4d7f7fd7ef06ea0bec9fd8bfb110a2c60f75a863ce6d127ee5591b81337515f60bed3ec69a3c3f5e672a93d7d92fb47f9408f0cbe8882cd0d0de1cbb58d44743584ff1aff90e8db4cfe27f009984cfc0ea20fc83841cfcb67e3a01d1ac096056331d10e91c383a91cc86a507443a47cf00e9435268706a0e225bac351fe325ff402e7c2b895c00d474213b998e423a8f7325c9ce8c06d7806bb9023fcce91d1c0331128dcc51c1c947558808ef008ff53a29d23d6c24ea229343c3f8711a0d49a187ff7ec3c58788cf597e60fc425ff163a963491631b51c3200644f97ec32525f9a6f4f0c8432443234bf61059a151743cf15ffc15f8c23d5caba0d03e0257b090b5c6115ea102e96120a3dc51828fb0560aa0782a05275e3c15382a05475c014b86a090e8cc1c650608ba7b52fffb1d3bf1bf41d60341d21d20e31d2870eb191207c30f40f4c1f0d6a675473d407c31d44dc1d51da9839068645a0fa1ac29f89ff254080029d15816f63c406501025204a59856cd21940204a993476c16334342287112d9ad42c1fefec11b044652094bdb32c84134b23354656c10abd1d6005813ded65813db37713d6025811ded61051a151643eb3ffc77fdf8c46007fd35b97d3e0f550fc00b71b8a90643338441e4a499adae4a253f8614d0d8961c446427526861ffdfb0f161e233d65f983f1097fc58ea58d24580c909a48e19003227cbf60c892fcd37a786420c88f2fd841668545e0e5d3c23fd04784cd114482018015f4c423c2611932088a6200822b946a01c6b03009198091a004023c0c27bf1909d622bf8fbfefc644640115a2533530214677241491e34e11e11244f0f6244353246e1224224470f60e41a17154388a6949541696a4d5b5fef6d436d42014438501ec81cca0e4a0b6b826304353ada02da183e5e40f97941d79ef4ada12da441d308ac10a0ba1f594444c75b50cff80cfe662cc4609236819c838f7479808297425f686615e85830e6a403b0f9fc5ffbf088432c954805bc62f030252a3511a3800ea000224cad52190d1cec1653432230711254dd6d42e17e43f9f4ca602201098e4220396c4fb0b9a0321998827b219a830f0b312930f83cf0a01fd849d6e800d0011de41209da19030d8673b4a76927639da4da4a720fcd281a557bb4334a20d87a06c3e1a54b88acd4b0c81c9fe35ff78e6fe2fe0266263f073b74b705b6083c8202d8fc98098c2074103cb958e38db863a1325c508e922255))) (d 18 (d 22 (bKL 0x27b4154b74b52689d7fc697b2758a7588b98006881591e08ca24c506ca24c112448347f44e3f640064036a126a1122462240224569723c499b2025c4586a606f0fad7f90ff9f4f29e02c8190b2f0dbd0a3e0dbc373463e763f242483f6d6d9bf1bbf17e1007c4c5c5ff1f24961a825302e071131d0101d03f2011da3ed02349c3a320519b8b07c3ea31ff029784156316311c11235400a5d078ef941a41820a8b9c8a38b894ab8a23aa27c198ba794a0a186a0d0c0b01f58aff11ff2d5389c00ae022035ae4b69b06a3c17da22212dd1d69fb6f6a18c30a6858430e225a15) (d 15 (d 107 wyM (d 106 zLC (jU 11704856 0x13f1afeffe3f021913c2ee6107516301b018616682cd5881c5013d4a036100007f66))) (d 100 (uK 0xa85440404d56) (d 102 zmF (d 26 (d 101 (bKL 0x27351a75861ff0c3feec30b0c18700ccb2f183c212ff8102bda4109978af64490e5e34da410b9798392084c4e0e225d9c55a93457fd7f4562ac45abf508fbfe0949f83f218bc0c7a2504a63d479704467e8d07a255f1ec187343027079e4ffcffc4ea733a1c26035f594c568b249ac9a23b4087932984c7821f399b821d35000806e980c3121b1483eb2ff10ffb6f05924f14f00b10310b2fb7a3781b91e8c0eca8c9bc500100e8c8eec6b247134a34404796006a0d4c8b41c45974987527fc0af9be84c4988355e15d279df35e0bc8b9102c63f3e2414fb634143f36c7c8825c45afacdfc5ff409d1888886b4ac80979c8391119025c61626b6c09608fd5ac8d2e14435322187112ad49ea9fee4c2a4aa46a488c0ec0448248f265264927269861a240b1e2a02a182c7476e3a94092382c78a88f5400e41a991743cd2e3fd3de2da92e22b8881201e885a5f7bc41b23dc0f721b57210574bc943d80f63f248f231b6a87b91fc943d91e6d007a8d4c8ca1c659751ffc727171250420e354222530056a4cc0c0ce44cd19d0154a44c8d7d14c02886870430fac3fe1ff3f62c3805c601863e8c9a822c13c11c1188f1a1e417e123352c1c8711c6d62a32fe3f86f82090d1e37e90080dc8061930d08c3e930ea57ff8057fb2be157c238041219f80afc41c8701709438d502524e959f831292252ce9307a810909a1ebffc2bffdd5f0abe0afc038041219f830e4380b84a1c6a8129274acfc18949129674983d408484d0e221a31) (bKL 0xbb38aa7350abfea7c164eac6ac4ed53d41afb4534f02212764b0047e9489645a41a4d496b092d9c8d1491a57eb183906864590face7f1bff49a0220872c4a9200b12421964503e628560985625a78e4510a02a38aa285645af8ec1863438298711d279d461ff02b7ccbe8618986219aa5e15b901e32f9cbe697825e44b90a850993c5433c268230fc9b278a8970e51a951643eb4bf91ffa642824200966d22e9014f0f483a123290587845c0c5c98ce6824e51708ba32180861494e8a01c4751e3fa9309337817812656150a7dfa49122379043364c2200c80c9620ead7c5ccc9a208c97ead8350685c530facc3fe25ffd6bc4ba45712b861c8de6d73028c74fdae46b3022b90c408a4333389ac2ac0d75f48b10c80845d12eb19d05c21e934383407119ed45ffa6611ccb897106234d3a1906251ca381914643023915138b738864e0999166d710ebeb47fe23ff74e68e28e11e0062aa70e86215254e54e4a674e87aaf180560313613873611636b8951c466b5b50fbfeb2d3ec7ec55d5ccc6c0c801f0a651653324f077e9f91f41f4df96317f64c5c5949f91f57e3183906860570e3dff197fd8f89889589587b805a9fac794fa4f827a95131a030cf91519d8c8180190fcc8d418ca92e1c835322c071119c6a09cd6d46975112a9a1bb80207f1189015cf00bdb1e3f1e58221406e03770a11c0013740186879803748ae037970919a9d1403ea0d7fc78e0f89f4089e04c41e410827e23ed088838f00b0161d92b2561508211f0011452a10f04b17ec30a65dc753157f9fe2a8e2a88b8907996319a380d021fd5dc8166feec904cc04cc5ec93fe319a663764926625c4986a48570facb222da1a37)) (bKL 0x328ba7b505bfee1cd6c56c468460ce979ca1ca1c90ce1c8aca34fc880893c857ce8c893c897c85835068544d0fac87fc43feef9c31860087810318e8282beaf95f25e77d64a5c48fde1d0378af12c1a73528240711ced279d44bff80e0f3630ea9cbc65e2571311ac401c1e02e9a38a48c0702583361fed7aa46c4f803f9b13cd8bf0060f49a171703eb57ff895ffaa7814ccce267002bf80988b4d4eb4b2a3a7bc14625333491858a64692fa401e41212f9a49e694b8824d4c0be1c466b517fd7a58d89ab9888335e2a4e0e40a0009cfdc1cce047f3127ba5c2886a543c0fac7bfe32ffb1f00d02312b12b0f700b53f58f29f49f04f52a26369f22a23869b5106a9f99193ca90e0c21c835322c871119c6d62abf3f8f8428100529d0e885ed909c4086134134d583123a26043ed809d42fb60819a9b1143bfe13c8c2fe062301b4d2efe12f9fdc00025b9bcbe8802fa99ac4bf2e425f7b07f7c44375b51bfe4e7f935552e257101b802407a42d6bacc2ba3e5502a83fc95e4a3dd4101eaaa59545e7b8b95403d44a54570eea2223)))))) (bKL 0x2ecc2c1e9ed499feea269914c88200a00413622b5caa25512541d44a6641720f13c3c8f6211c3cbf0e49a9312c3eb2eff8bbfee4e6bb15d85dc0240090691b9978e527293924ce4eac16ba80dcc6a0738724d498941c475b509f8d7f7ff1f810c89e177508368b1059801ac1661676c5e200311d48166006b25a3d982ca68644d0e57fc47fecb33c4f002bc06209aeb996e9b836a6942c591abe50200a91a8b99a9e691afe1a63432270711d6d42ff10ff9fa78a7805881885b5e8c0ecb6d090090f6d4dc83d04c7e269b6848448473760d41a951343c288cf6a4ffbd9cc662401259419d6cb64d3d9027a3a5e03f39d8ceaf830594d498741df7407a6b515ffb7e75c6b8975fea11fa7e32c9f81f14a94c66a3a604c9ffd9306c3fe71d5f9a624c8ffd84b4facf7fc65ff27e23e6562561ee016a7eb1e53e93e09ea544c69e54ce1a65403067e606b3e654454fe1c834302a8711d6ced413fc6bfe47479cdfc5fc04cc4d1c1d0247922122cea0b65d68740747d6bdac748e389d60123b3a23a47ed60d41a1a1743b7ffcc9ffa4783fc07e3c5722b8dfc02e5c7f2e8fa93ca1eacf04f931c7972ccb94631132e48c411c01c37bac79728b9465c82e4b882890e0e01c64475b50bfc43fecf3027c813e0b10c4b5f3d0f01d1c1471d9034f280a0c1a7b79fa67e9a034e0f3a0a847bd834c6864580edbfe2b7fdff9ad8ad801b780b14739f5023f5fe9fe0fea3c4f69e3c8ae4ae9ed673e6d6bfe63c43cfe1e834302c87112d81c62a34d0d49a13ff29d0d7e138a71100191b26b53ea3d279fc21682165084254208434806bd3650d7cfc260c39a9714438f1affc95e86a7c1fe27fa04e7e07a883f907841e7e5b9f8ea03a9d9e56788f816398ea23e01e405b06a60139fea6399a8ea43aa3e7a03aa8728d0e8ea1c6bfe4ae84cf83f89fd0267e075107e41c20e7e5b3f1d00e8ece567110058ccea22001001e02660133f998c8d47443a47ec81d5467ce7fcaa16e00407e88a877246a5424231fa805a10516d28ee6c12435281c072d1ed09a14a3c1091ff27889aa9205287fc518f0f3e2e2b3f2f128c10f1b887f0a35e5e8e1b8f50921a1d1343ea6b4fc6bf92a834e0f89f0086113c09d34520a50b94b54e0d00a8153b2564a019522a2d1bda11522a8f580aa8aabc477fcd40d70041fc6a7d1833a4c00a701a9a70a17365440d401c98ae06aa95470170d42c668704b0e5ba9343ff8d703119fcd061344a9134426d004029ef319d434533589d344120a3cc06a201f1aff899c1f13e810fc0a883c82104ff1b4c042084ec9592b070cc504c008a2841a4c2424851c4e4435148b97ff82dc00407e442bf908e106b090c84421994c4160c090c42b4b110888e902a8594d0d0901f504bfdd285284495d8c107b3e58a19a29e28dd9cf0dd8cf1a2b9d9830e08443c0efa1a4d)))) h (by decide +kernel)
private def bKM:=tree85 d (rL8 [wyM,ziR,zCE,zlk,zFg,zqq,wp7,qrT,qjN,zvY,zmF,zxa,zgK,zJB,zqi,qxg,zLB,zOo,qq8,qnj,qhG,qw8,qjv,qw9,qc1,JCA] wyM).get (rL8 [(uOw),(uU),((fun t=>jU (t%268435456) (t >>> 28))),(uE),(uKF),(uH5),(uIF),(uIR),(uLY),(uIP),(uEY),(s 6 7 4),(uRi),(uUM),(uUL),(uTl),(uPY),(uAl),(uQ6),(uHY),(uIz),(uO6),(uZ4),(uOZ),(s 6 12 4),(uA7),(uQp),(uEb),(uGg),(ua1),(uFF),(uFp),(uG),(uTm),(uNC),(uRz),(uLi),(uAF),(uSq),(uK0),(uH6),(uKa),(uW5),(uRf),(uLt),(uRh)] (uOw)).get (uOw) 7 5 6
private theorem uCo4 {c:Context} (h:known c (follow VHW.get 6 true)) : False :=
 Gap74.udq (d 18 (bKM 0x164e6a44bff7f12e312e25b020246b9862da20952da32a11927f1e9fa258225a79c30854911932e618bf27af200cc18cc31c330930d0b0ce17d6513fe289ff3fa26344c0144f038809281da3b1c64a47c0a5ed6a5cb388b327d8e310c4f10c0218c43316761159a941742e07335269131fec109bdc4c4626224a81288000e49004a0974f1706a5c13feada82137944c022613e136909b6401195893e1cc084d3426b426d84da685c720beb2bfc79ff6317da3e28f805620388568e03a093f927849e7e699a52256bc90804227e3698d82529e29aa52753844449481f0d8db0728d0d8dc1703ac7ffe1fff9fff1fe007fc1f1667dcca0823170d10921602e72e85109253ee6d89e4008190642c1c7352e2985c0ca8908244100804d2b0240faa0207a19026590a40440e13) (d 64 ziR (d 64 (d 65 (bKM 0x650f166769666a6b5f087f7b4c98930042004131d20690080397699c680336c5708af6c2a0019859cd4a0881702546eb6a74ffc0a0bcd77474e2e9cd0d80432b1e0141744d06000fd5d915d69000154cae8d774b95d02ba8b4cd91295d5b882cd4b0c217117f99ffc087a7198c022eaa05428021cf2ca27c087a11e7120b9873472f50d24c0da304b983ce473f0d3121b1642e07335b517e10ff5261b664e24e00a20220a7f494244f800901d5db338d83b1dbb24984abedc66c1d8c3106a5c510b91023547b409685f08fde7f9d041044c281c0b89a3405aa4400283e1b) (d 15 (d 105 (d 106 (d 107 wyM zFg) (jU 17109651 0xb6ff816df376d9b6c87683f59f805b7c89984cec7e2fd857c1ce463f2be7e1eaf938fc87e3f)) (d 106 zqq (bKM 0x699199d02d38e11055b9bc21ac53f74ff82bf6a62a60a625e02677695e93e89e7e2970de7f0e06c06c13e00e13ec8e8f4e57664e22bf90e46c46c49e09e40e28e44e6359bc0b1f95ff6183758d625afe811f809f93a5c40c70d23aa0a8d200bb0791e53a4e60c75f9c6223f7ea92ad48ce4a18618d0f0c2171cf83ff6ffefcf00e707882baa04bcbd17409741571f30701c01c44fc92448ae89b6a4f83e225f332709c20c0345c8130b31a2119c2ffddff611dac56474d90c6e9745a14837849fdc140a0b8847cb5fd98c42fcb928944b05a2c8a6145343c2985dfe9fa6ffb0e57db4d8b4d8898811ca44ca72ba458983f822c085faff18200a38a680a6860b8e0b923f9aec18991fc0c98ad8872bf11fc11fc45348534982c182d17608c14c4586884910bfe9f8bfec317db162c588b2020a442810df359307c1ac10bca3f2e0c2094723408d0086f210df8ec35b8fe01332c4437df91a446943610da1d8486987a8d0f8fc171dbfd86df6ed176886c0322092c8a6dc1567b746d9f864b1b33f7081d80ec1b71dbb36d7f226d710dbefcec47626d836d1b646d30e49a1d1bc2fb9119d8dac2fe27fd0c0e5f0c8e40a6320a0d2a6105125020c241e7eb059845a08b484419d92273f592d1d0c165343c2a85c0976b08bf89dff41338f860408e18102298ec812823492982412448d111903b5832841c820ee2c41624470083ba884442ba2448e410771624b14744307a4d100f41702c6794fdd7fb9e6544a88553e91ce794f24e73c118b15710020a38032062458881143e4a408888fbf10421fc5333cd09f75fd04f011dd0d092fa047609cd9c91882320d408119c2383232949608e9020447cfcb0510d4d8a0175a5dadeff137ff7f758dd603d8016437a78de547a28e4a389be40e17079849e4107f8ab02ac6107fa6ba1aeae79a041fe2ac4ab239aec20a34343705c0e98302b80e5fbfbcffbfcc7341c8322c8739d1324d020e1307cfd6058c22e822e9344d8334d3d62591d360c31a191402fb138e055bdac3f5e0ff9e2e26260646769e9e8e7f60e7ee04041e3efee566e23f8e4444fe1e95c09d1f97f17ff64c6488f01e03cc29c34a699cc183310ab6c089fc70240483f8ff570e7efcd488a7c8e448893f8b04f3f3f8db1f5ffb11b7b3d713d732a5003b266b48db4935301f049a102f5869053f3f26301b301b308db18db2263308c404c664b34e5111b7c26321b321b34708c61061a1f2202fe7b1d53fec3cf7b6a98b54c409828b00061953613cf681171e45c4ff54e12123f2d481aa40d521e7b1f3d9f8464c466d4d837ef0879ef7e6a92354988cc0466ae24d34384405f5aff10ffbf027c813e0b10c4b67021e4250a02fe070ecfe4090c1b740dba54053855d34f90a432c0b355834c68685a0b813a854a5cc9c70d8da2adcded69ebf0ffa3fe7cc62301b4d2e7f2f93cfe5f159fdc04023190d16374b94c9e0b117e5c84427f1248fd1d554095087d21843fc7211210216a94cb31706543e1315870873fcb24314308728724838844326b365132f996ee90c2e0ff806a68211756d0507480141ba1029f8bfbf2ffbe3027833f327727f26f3ff0b3f70a0a1f3f034326b373f34b0b22fa774a4a7e250bdbf847ebfef964b3fda6c88f4cf2639f17e667c47880407f6bb539ccfe7fb223d8c91f4c47c82411ce6c53139037fbf81a303502e902216cef02b90410682d0829ff410c307f32c10302065996a3644d99f82216e060d73499648189033f88acd0c0d6173e0e5ffdf797a2870fc97ae93f9379fb00418ce0e0e4e01560554d0627f23d041ddf3a3bf0b2921b1402e2c55ac938fe0fff8b11600d9da4745a859ef8113f1c0b01604628c14929230709dd9a3123f2391622c56c2da1825a6147033e2f85c0b0e6fffd78af3807b4c0804be6b46aeb8046bcb81702e614125c0283b0bed398225f85c8b9172c2185d81861c0ce0b8173a3ffdcf84f8ce8f18c30138230e79139df8022aee403c03c624425d8c6e833ce3c43de187042c2605f59eff26ffefdd66eb03d802d0de7c6f27479351d28e4c1c2e1e624f3eab05587841fe083fc6b9335d59e64df3eab255919ae6c41448646b0b81325f))) (d 107 wyM (d 106 zFg (jU 13865625 0x4ff35ff3ffcff04c3c9918743083db62f5cba0e83c2bf82bf4a8b64ba560a8ae46ac9dd282430ddb1b))))) (d 56 (bKM 0x3ddda1ada89fe35ff2ad7f8ff02664c8e1d1e1078b6b5c5d03a30afd057ead8972563048e549ee8a08866b6c1a735302a85cbf15e47fe191ffbb238591c191e0153100b8ac8c614c1097163fdc273215cf5853d53646cfcf5984588a44560b8173173b4273a3bb514f4649fbfea2a1b1363f117a29ee29af04429185d4fc53f1b2363304910c28a76d9f3182ce6a584e0beb1d69fc1ff9017421200264474bcf448c8ed6c30350fb3050d189068170315ef475696a6e1a6b44170f7f1effc8880da026b209ac1e997906a11a7a98683d1398889860719641ade47047111806b7ad88d84d07ed028e41ade4714723b630720d0f8e417c6c8ccee4d7c5fc4ffa181cbe191c814c64141a54c20a24a841879fac166116822d2110674739fac968e860b29a1d1542f154f6119fabf73fcf61f9bbf048927f8a769a99a0d102a28dff60681a789624621842fc0efaa90ef7e691a8e630aa7f115655fce9feed81158e27c027f413f8aa3cc4f8993f71e221ed3d970c3e729f8e11c3c383c1c1e6926d2b2413a3273f1ca391b49b0e4121e1c42ec5eff26ffefdd66eb03d802d0de9c6f5479351d28e4df1e0e1724f3eab05587841fe083fc6b9335d1e67cf34eab255919ae6c41448646a0b81d67bfc9bffbf759bac0f600b4379f1bc9d1e4d474a397070b9279f5582ac3c20ff041fe35c99ae8f33e79937cfaac956466b9b10512191ac2e06fde7fa3403320670c84948cc0ad88514a8418f3fb0b308b4116a120a4fe53ecad1e182c868684c0b95d492bcffc07fcfd44e29c4289a3861fd3e9f33720e48bac83790220aa9160fd62bc989340c39a971342fac4fe1ff92005e112004d13abcf9d06417330677c907e9ce14335281a85c0c17ae67b50ffeae8f1788d766010695f2f82c5e450f94c6e3f295ce0b4581c0e16304f6e57ad82ca6a684a0beb350335a93ff443f84e24e204b40ba2421f2a270e4bca2bf7f5a026026830430d0e56263616be9e264268f0e30e8299df5a7fc47fdf8c46004fd35b97d3e0f5217cfee244190cce13079ace66b4f2111fc30a6860460b815a47) (d 23 (d 112 (bKM 0xc6ee2a1e18cdf8fc37800434e37d09209d48051130e08c2fd141d5a939c51069b9c9bc21adcde497fefe3fc7e23c4128d540e1b321652ea2e492226324cff9a049c3726e21c1722e00e01d03870d8059e73775cc18734383085fd7f98d4d7716a41a903b7ece3fc71c44710975a3930e81fa3f2ecc5d2270dcf3f8d4d8904e54ae036d0bb02b80ae1edc97d5fd5235676244db2350c39468807e0bf8796ffeab9fcffe3a78a791da4fa3ba08bd9584590a8ac98b4dfbb82c02c0af8598409408872af80700700a10f865af7a3b92c12c32fa38d66f80009807f05f0318fb8b49050508fb3fa388880b4869da5fc516cc86490540954140808ea545f2cce424446232fc097b93f8fff8e23bce97a3e87a327fbde0781e258660691a2501e87814050081394ea2fe5e4791ec589e42985180d08ba1711d078847c23fc21fdd7fdfab011f85622d5fa047e47446811f78c43b2604c423f03c83923446cfca1908fdfa624c8e8ca394700c39a201b82eb860c5fffca02fd5001a944045995c1023c226132dd1f530d47f3bfefcb12cffb20c447c6d0d4d4c5fbf11e1605886b8148512021434080213b523f047a589647849a24005e578b6f6b2ebb0d87cdff1c62301b4d2e8b42a3fcfee060301c4e0f27924ea670394d4bf2e462310c068927989ea7037ada1683e8ffdf8e0380e7f3a5e90a208ff9fde0781e0d8b60c932471d8699cea2fe5e4791e4681a8713a614634402e85ec9c061000806e180f0b8b6e6f6b2ebb0d87cdff1c62301b4dae4b42a17dfcfee060301c4e0f27924ea670394d5ee462310c068927989ea7022388f01e89ff0a7f75ff7eac04fe1588b57ec11f413f93c47908fdc3472c058027e427e2794f6fe73cd7953572c458a784f3f4e618734403785c8eb24248bf3bfefc588b3f7640ce392d42c847ddf3f8e0580b0231460a49491838466cddabc722c458888114304b4c5e4fd9380c200100dc301e17d69e62e613e7ff7818990809bab9595818a888da08fcd4c8c494c0808300c8cae6a7901092fb068d71d333ab850e0bfc5ff9f91891805b59a6b99487a91f8c789a30b0ff5c8a1c94381121116b52d06b06b0211692a6bf35d4fd4033a3cb38dfcfe68b3027f89ffbf1d88ec026d2b4b399cc1ca44b156097ddece4b315983449a24423641caccd6a59f96777212be4064438b593a075b38d3b043723d51f9abfe59d8e257ed687ad00238ec572932b24110ce552202a74b0a4b8bac758e147650a3b1a545d12ba12a254928095f104af7bac575a2ba343d22880810b9b6022a1e855fc74ff42273e009fc827f0aa6627e269ee6220f64f6a187c729fc70471870741c1c84834a34804804893a3939fc714723b490390380720d110fa17aa685ebe2ff13ff409f7f8663981663906839fce89a841c3e7e6018612741272184e938060189e55a06079f984623cec186343e3185c79d7c3dfe26ffe8147f2eb1bac07b002c86f3f1bcfe8f451d41c2e24f3f2c80b23083fa083fa87d21f6a3d4df3f2c88b24787d841468646e0b81a3066bdd6d4258ff71089e4601879854f2650485426114caa5c6608202120c42f240c56251) (d 113 (uA7 0x805154e82) (d 104 zqi (d 99 zgK (d 119 zOo (d 15 (bKM 0x280ab5270d223336b737b5b62e8b13b1605fa9c2ff919962581621a5697a1e83a3a64bfbc0e038bb66d0735cab52fe5e4711c498268d90622884980d08ba173a06a7e167f7affbf3580a9e0d620f105901c2469b747fa1fd36e79b3f638250128436fe3fa1fda464b305b88dbf18e49424a239fd8678fdea7957f077d5ff62fd96259967195637a0e81a3c67eb8000027a681b4623bd8bf8b9004023a68388518d0e0ae1719a7ce53feeb34c532040d3fc53209f96a2c9c984fbfcc16058839f2c8b37e65889fccc962591d660b31a1c15c2fb9bdac21e509fdbf1dfa3e3871c0841a490704268b1e81bd1e287841b884f72b9339bc31c58e10d81e10f001b00da04d18d506fa7cf0c1c935363505c5ff4f4fec7fa9a8c461b69984229798fe663129144807458100814013ea6a1dcdca667189d84b8b8b077dbfebd5c5c1c05750379e8e8e15bf302021b10ed076541d1c141402703bad51be19111358ba288490d110b217033fc29fbaff31884fb5404fc2a22abe811f2744d025ce2ae4010425e2b2ac9344d9f2a4847df904423a6c16634382d85e354cbf3bfe6318ccb12cffb20c447c6d0d4d4c5fbf11e1605886b85c972850d6ed48fc11e962591e14244558788f18090412c01907dc16dee4f0d6d81e047e2ddc617fc72c4b02dbb423e5a8b2397efc8f0b02c118c6149524c190af73ec07447e11e96258cb725ba612d1179fe5dbe1f23787fc7188c06d34ba2d0a8ff3fb8180c071383c9e493a9cc0e5352fcb9188c5f0fa251e22829c093c5d3e0b05817f1ff3f188c7f3099dd2ff17adc04023990dae9729a8bf2e42211ac563f58894f75d361f05817f1ff7e3119fcd2e894223fc9a970381ce6421ac1c92e53517e5c8e47358acb09510929a1f1502f75383c13f0bfb7fdf8c04f033f9a5d3e8f47f9fdc140a0f8fc06436b98ce64b217e5c944a2783d3d62293bf63937ba35b9ba93798302703313349b0cff8e66266066c40f09be409238a00a5b679f937a9b19b0b52b528e3d43f9354df84dfde390644601fc13ec99c22c1bc0d45f7dd3fa394894814b68a7da6f9bc83789531249375fb5d129969d3380fb2e353ef9f69f1a1169ce05edcfa7e2fefcbfef8c09e0cfcc9dc9fc9bd1fcfdc28287cfc0d0c9acdcfcd2d0be9dd2929f892df2e0c4ffff240ba50006a284096a02088421071a2900a82e74d3ac7c833fb93fefd262931018b1ce3e4331dfa4fd13e8e63471e00f0c207a081fa3e6af38fa86ff7e3c21e37a3c43926864640bee1a677677811ebbbaeaff94ac13b312bf0d68b5a81d91ca895a44262a822044eaed28e7581d661476828ed1740dd997472b80027f2b9f9d6475a39748dd887a8d0f8f817d631c04540d0abf8e9fe44c044e7c013f904fe154cc4fc4d3dcc441ec9ed430d8e53f8e08e30e0e8383a6900136932747273f8e28e476940110e41a201dc2e0669bf3b7feaea6ef05b8adc918205251a0754c42ba4159b406ea6fce167041c0ba45d003801c23b2af106c4e203b4fae983926a70660bcf1ad33d5ff9008055fcab8d5d05e4b7577939c7660e70055f46513e839d020edbc193d032791c07553aa03813998367c38e00703feab07a4d4e0e4175bad54093a385fde7fdfe639a0e41916439ce89926a1070f9fac0b1845d045d2689b06deb12c8e9b0618d0c0a017a3a9ca667f889442279180580287c9e400002182426135caa440204190421c35f5abf2fb6ff96dff3f6d9b6c02dbc0ed07eb3f0f44cc26763f27ec1ce463f2be7e6e3f21f8fc4144a48500b819a55) (bKM 0xc8a0cae82a9a2d24f01109fa596037afabcfcad109048d2492388d057249808a55c932378910ae70c7611e8e695fa786f836e26dc400903722fa87ad4545e5450a8aee2ec04e009c3afa55f46fb877d4efa17dc0757c9e1b836e25f54eafc9987a1764270845bc881aeefac1eb343e4205f5270f5ff8105e5147c3d62f5893eabda55e14b888a390abf957b47e51b9fd1c1471fc65f1af88a3a5eccc310abf8228e4451c51c4105e5885f82c43d46870790beb27f1affc1471f8fe049927e1a628c130608d20ab00add402a0a9859d059d288a0aa3432a23a504a92a8ea30618d0e8ba1703475258e48707d3f137ff03d748c4dc4c4dc40d1c80574a7ebd74a2cfc383c8545dbef2cfe9154fe9154e37a44c7708383da467cc5c31a915543d7443d75a37a501eb845206864890beb490258542d0dbdf51380f84c1f2678c2449de8909d64a4f2194a923122261a4ff4b50edb6aff3f3544d51044807290cc101bb11fcf80bed2e80d40352cba6edb0d49219ab0d2e90d443511ddb43b443946a60600b95eadf1f6f6c945854982dcb318498601b469c3c2c821240b66e759b32c7b252d46067171c464c47e78590c2c80c345221685c8a9fd54824a209001097cd432b651940854c131901408810664e21))))))) (bKM 0x4e0f6a4cdff7f3363336249e408652f66428209185b03a181a3adc84669fa668266a7981a1818ce124bd99dd27a6694e10a7a3181b0930d0b8d617eed62cc2b828ff0828ff7828860a200414701428819a2b858c7cc1f330c64240c8146422bc9a464295820497220c8046424b85b46422190a1608613682181e02e062f7677475696a1a66714f7133c3fee34d0c50c80808001491557ca34a34918e3521ccb9084084cb91e8a472e4212213f8974f16da2adc88ded6d8ba5dfe4f07fc798c460369a5d0e83479fdee060317c464315a0cce5352fcb9188c4703a2c86610503402885c08e7c1ffb7ffe7807383c415d5025e5e8ba04bb0abf98380e00e227e492245744db527c1f112f999384e10601a2e40985980d08ca17a8654341580283f788662957f077d5ff62fd9625996719563798203a082033c7ebafa4821087088ef62fe2eee9204214634382b05c7711e7e5eebbfd8efb3a274ce9d94ee6340998502020da29fbb3fda6a9051133a222f6c77e6d062dea9854b7bdfd71ffdc1e7c78f1e56480a200997063ef920e9cca3988e13f760b078e3838e17b8dee00b07ae620a0dc1a43a107902c1e38e4e392f60bda39845e98828d1010017d82aded6ba06320e8fcbf8bffb14f63c0780f30a70d29a673060cc42b5b3f8e0480907f1fe324a4a873f7e65c453e47224449fc2ce687c620bbcb57c3c717fd8769b62c58b356001429a53774e251c44791d8790170091024430f1c3c92c40f0c7969a54377e258067892244898f203cab87a8d0f0ee173bb93d9c913ee7f72682848884792901141019281037a120fc5889051ae8012435301f05c58ab632d92323c7fb3ff70cc388730a66d11a5d08fcb8ff790402621483804008010cd9472ae23cb785737936142ce55b194e8c4476b3f69fedd324493fc4c40b0c35044142c5b3fc4fc45d1c08a020701c071da416682ce08b80b3de8b0ad5f99ca417ee3fcfd114491444856148910844670e327c6a72184318e889c687395200b31a981242f84ab5b793e5f527ee7fc74c5304c933ed04fc9c8f14c4764cc4fb9c02008c4fd4ceb39c272ad49fa13e6720882474d857ab8b1df15bacfd27ffe4f027813df1e9df4a9916c55222d6cc9c0cfbe05a02d045c62e10354a9d94d8e73351dfd40c7be45a22d122c116895222986a40d10f0173be30759fa4fffc9e04f027be3d3be9532418aa4482d173819f7c07803c08b8c5c206a9500e94f5e16a3bfa818f7c87843c245831c07669560d481a21e02e045600ad3e10ff7f08461091ff10585c24cb401e244ca84c8415b79334a869a80ec81d934a829a8fc419a653dbaaf1492a0a6a23b24765fc4566870750b95d4eb633db3fc0db3c6f6c9db245714f4032af5001b679131f6c4ba927bf5083115930e1102fac795b03f845ff9015ba3485a4006062460601df8c3c3627ad12b28892445390b986b4e2282243ce4c1e8452c2b85c0c17ba99ccf5ffa7f45715720110b22f53b31d23f10e21f36f19d3cd27e6aa722710e9b791f350e9cc25d3f5a4818bada83c9f8d7f7ff1f810c88e1305b962b18842ac5882bd2c5a0d30af825e008208ea40af8d26a3f078816534382a05c5fe27feff31cc0b31c8351ce744c93508387c822f16058c22f5344c9330cd3408bc5896474d830c6868530bb5025b)))))) h (by decide +kernel)
theorem uCkq {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46:ℤ}
 (r0:weQ x10 x29 x12)
 (r1:whw x10 x29 x12)
 (r2:weu x29 x13)
 (r3:wdV x29 x13)
 (r4:0<=x33)
 (r5:wpb x33 x29 x42)
 (r6:wk6 x33 x29 x42)
 (r7:wdf x34 x13)
 (r8:wqZ x34 x13 x42 x29)
 (r9:0<=x35)
 (r10:wiO x35 x42 x13 x10)
 (r11:bZx x35 x42 x13 x10)
 (r12:weu x35 x23)
 (r13:wzr x36 x29)
 (r14:ze5 x36 x29 x10 x26)
 (r15:wyq x36 x29 x10 x26)
 (r16:zkP x37 x10)
 (r17:wdH x37 x36)
 (r18:wye x37 x10 x36)
 (r19:0<=x38+x46+x4)
 (r20:0<=x38+x25+x5)
 (r21:woR x38 x46 x4 x25 x5)
 (r22:wqA x24 x30)
 (r23:wqA x25 x31)
 (r24:wdf x32 x24)
 (r25:wdf x32 x25)
 (r26:wfS x32 x24 x25)
 (r27:we7 x10 x15)
 (r28:web x10 x15)
 (r29:zGy x4 x5 x16)
 (r30:we7 x25 x17)
 (r31:weQ x4 x5 x18)
 (r32:wwQ x7 x6 x19)
 (r33:qVx x4 x5 x20)
 (r34:0<=63+(-1)*x4+x5+64*x21)
 (r35:wjT x25 x22)
 (r36:0<=x10)
 (r37:0<=1+x26)
 (r38:wik x10 x26 x39 x44)
 (r39:weQ x42 x39 x24)
 (r40:wed x42 x39 x24)
 (r41:0<=x29)
 (r42:wdV x29 x42)
 (r43:wwq x13 x27)
 (r44:wyB x28 x33)
 (r45:wgY x44)
 (r46:0<=x0)
 (r47:0<=1+(-1)*x0)
 (r48:0<=x46)
 (r49:who x39 x11 x0)
 (r50:wiS x39 x11 x0)
 (r51:wed x3 x11 x25)
 (r52:whw x34 x10 x4)
 (r53:whN x39 x24 x10 x4 x23 x3)
 (r54:wdf x40 x37)
 (r55:wiF x40 x5)
 (r56:wkO x41 x38)
 (r57:0<=x24)
 (r58:0<=x25)
 (r59:wdf x44 x30)
 (r60:wdf x0 x31)
 (r61:who x28 x14 x0)
 (r62:wiS x28 x14 x0)
 (r63:0<=x41)
 (r64:jOk x10 x29 x27)
 (r65:xek x29 x27)
 (r66:0<=3+x5+x27)
 (r67:0<=x40+4*x4)
 (r68:zeS x24 x29 x10 x3)
 (r69:0<=x45)
 (r70:wnn x7 x27 x10 x4)
 (r71:wqo x7 x27 x10 x4)
 (r72:wlJ x8 x39 x24 x28 x10 x4)
 (r73:wmP x8 x39 x24 x28 x10 x4)
 (r74:wki x6 x39 x24 x5 x10 x4)
 (r75:wk9 x6 x39 x24 x5 x10 x4)
 (r76:wj1 x9 x39 x24 x45 x10 x4)
 (r77:wjW x7 x8)
 (r78:wjW x8 x7)
 (r79:wfS x8 x6 x9)
 (r80:wh8 x25 x46)
 (r81:wdf x11 x1)
 (r82:0<=x1+x11)
 (r83:zlb x11 x32 x1)
 (r84:Fe3 x27 x28 x41 x11 x39 x15 x1)
 (r85:0<=(-1)*x4+x5+16*x16)
 (r86:wdV x25 x17)
 (r87:wed x4 x5 x18)
 (r88:zhS x7 x6 x19 x43)
 (r89:xpU x27 x28 x41 x11 x39 x1 x4 x43)
 (r90:0<=41+12*x27+(-4)*x28+(-10)*x41+4*x11+2*x15+4*x1+(-2)*x4+x5+2*x43)
 (r91:FVq x27 x28 x41 x11 x39 x15 x1 x4 x43)
 (r92:0<=14+5*x27+(-2)*x28+(-4)*x41+x39+2*x15+2*x1+2*x43)
 (r93:VfC x27 x28 x41 x39 x15 x1 x4 x43)
 (r94:0<=57+21*x27+(-8)*x28+(-22)*x41+5*x39+16*x15+10*x1+(-12)*x4+13*x43)
 (r95:0<=(-1)*x4+x5+32*x20)
 (r96:0<=(-64)*x21+x2)
 (r97:woF x25 x22)
 (r98:0<=-33+(-8)*x27+4*x28+6*x41+(-4)*x11+(-1)*x39+(-6)*x15+(-6)*x1+5*x4+(-2)*x5+(-5)*x43+(-1)*x2)
 (r99:bZa x22)
 (r100:bZV x39)
 (r101:(0<=-1+(-1)*x10+x29+x12+(-1)*x26\/0<=x10+(-1)*x29+(-1)*x12+x26))
 (r102:bZV x11)
 (r103:zhZ x6 x19)
 (r104:jMj x10 x15 x39)
 (r105:bZa x18)
 (r106:bZV x21)
 (r107:zsL x20 x21)
 (r108:wmN x23)
 (r109:wqL x17)
 (r110:wgM x16)
 (r111:wj2 x22)
 (r112:Xmy x10 x29 x12 x13)
 (r113:Xmy x10 x29 x12 x42)
 (r114:(0<=9+(-1)*x29+x0+x14\/0<=-10+x29+(-1)*x0+(-1)*x14))
 (r115:zM3 x19)
 (r116:(0<=-5+(-1)*x7+x6+(-1)*x19+(-1)*x42+(-1)*x39+(-2)*x24+(-2)*x29+(-4)*x5+(-1)*x10+(-2)*x4\/0<=4+x7+(-1)*x6+x19+x42+x39+2*x24+2*x29+4*x5+x10+2*x4))
 (r117:(0<=-3+(-1)*x19+(-2)*x42+x29+(-1)*x27+(-1)*x10+(-2)*x4+(-1)*x5\/0<=2+x19+2*x42+(-1)*x29+x27+x10+2*x4+x5))
 (r118:(0<=-35+(-1)*x19\/0<=34+x19))
 (r119:bZV x15)
 (r120:zL7 x18)
 (r121:wgM x20)
 : False := by
 have r:present (jYX x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46) VHW:=⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨⟨r7,r8⟩,⟨r9,r10⟩⟩,⟨⟨r11,r12⟩,⟨r13,r14⟩⟩⟩⟩,⟨⟨⟨r15,⟨r16,r17⟩⟩,⟨⟨r18,r19⟩,⟨r20,r21⟩⟩⟩,⟨⟨⟨r22,r23⟩,⟨r24,r25⟩⟩,⟨⟨r26,r27⟩,⟨r28,r29⟩⟩⟩⟩⟩,⟨⟨⟨⟨r30,⟨r31,r32⟩⟩,⟨⟨r33,r34⟩,⟨r35,r36⟩⟩⟩,⟨⟨⟨r37,r38⟩,⟨r39,r40⟩⟩,⟨⟨r41,r42⟩,⟨r43,r44⟩⟩⟩⟩,⟨⟨⟨⟨r45,r46⟩,⟨r47,r48⟩⟩,⟨⟨r49,r50⟩,⟨r51,r52⟩⟩⟩,⟨⟨⟨r53,r54⟩,⟨r55,r56⟩⟩,⟨⟨r57,r58⟩,⟨r59,r60⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r61,⟨r62,r63⟩⟩,⟨⟨r64,r65⟩,⟨r66,r67⟩⟩⟩,⟨⟨⟨r68,r69⟩,⟨r70,r71⟩⟩,⟨⟨r72,r73⟩,⟨r74,r75⟩⟩⟩⟩,⟨⟨⟨r76,⟨r77,r78⟩⟩,⟨⟨r79,r80⟩,⟨r81,r82⟩⟩⟩,⟨⟨⟨r83,r84⟩,⟨r85,r86⟩⟩,⟨⟨r87,r88⟩,⟨r89,r90⟩⟩⟩⟩⟩,⟨⟨⟨⟨r91,⟨r92,r93⟩⟩,⟨⟨r94,r95⟩,⟨r96,r97⟩⟩⟩,⟨⟨⟨r98,r99⟩,⟨r100,r101⟩⟩,⟨⟨r102,r103⟩,⟨r104,r105⟩⟩⟩⟩,⟨⟨⟨⟨r106,r107⟩,⟨r108,r109⟩⟩,⟨⟨r110,r111⟩,⟨r112,r113⟩⟩⟩,⟨⟨⟨r114,r115⟩,⟨r116,r117⟩⟩,⟨⟨r118,r119⟩,⟨r120,r121⟩⟩⟩⟩⟩⟩⟩
 exact (zwW 6 (zwW 56 uCo2 uCo3) uCo4) (load r)
theorem uBcM {zF zH zP zPay zQ zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zl zm zo zoPhi2 zpi zs zth zw zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r4:(((zm>0)/\(((za+ze)-zi)<zm))->(((((za+ze)-zi)-zm)%2)=0)))
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:zmo za zh zo zy)
 (r8:wsP zth zo zg)
 (r9:(zm>=0))
 (r10:zoz zm zth)
 (r11:zor zm zi zk)
 (r12:zvc zl zm zth zi)
 (r13:(zy>=0))
 (r14:(zy<=1))
 (r15:(zF>=0))
 (r16:(zF<=1))
 (r17:(zzd>=0))
 (r18:zmx zo zd zF)
 (r19:wsP zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))
 (r21:zFV zm zth zi za zR)
 (r22:zrv zo zg za zR zth zm zQ)
 (r23:zlZ zpi za zi zm ze zh)
 (r24:wlq zpi zT)
 (r25:((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\((4*zs)<=(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))))
 (r28:(zg>=0))
 (r29:(zg1>=0))
 (r30:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))
 (r31:((zl%2)=zF))
 (r32:(zs>=0))
 (r33:(((zb=1)/\((za=0)\/(zm>0)))->((zm+1)<=(zk+(2*zi)))))
 (r37:zHk zT zk zi)
 (r38:qbi zpi ze zR)
 (r40:zTW zo zg za zR zth zm ze zi zQ)
 (r41:((zg>0)->(((zm+zi)-ze)<=(za+(2*zQ)))))
 (r42:(zyy>=0))
 (r44:zA8 zX zk zH za zR)
 (r45:zBK zY zo zg zl za zR)
 (r46:ztz zU zo zg zT za zR)
 (r47:zuJ zZz zo zg zyy za zR)
 (r48:zr4 zX zY)
 (r49:zqB zU zZz zY)
 (r54:wkM zg1 zzd)
 (r55:(zd<=zP))
 (r56:((zP+zd)>=0))
 (r58:qlA zg zi zR zth zm zh zP)
 (r59:qDH zd zg zg1 zP)
 (r60:(((((((((((6*zk)-(4*zl))-(2*zs))+za)+(11*zd))-(4*zo))-(za%2))+(28*zi))-(6*zb))+(3*zP))>=0))
 (r62:(((zR-zT)%8)=0))
 (r63:(((zR-zT)%16)=0))
 (r65:((zg1%2)=0))
 (r66:(((zR-zT)%2)=0))
 (r67:((-((zX+zU)%2))<=zw))
 (r69:((((-(zX%2))-zY)<=zw)\/(((zZz-zY)-((zg-zyy)%2))<=zw)))
 (r73:jCX zk zl zs zd zo zi zP zR zH zw)
 (r74:(((((((((((((12*zk)-(4*zl))-(10*zs))+za)+(4*zd))-(za%2))+(49*zi))-(8*zb))+(4*zP))-(2*zR))+zT)+(2*zw))>=0))
 (r75:((((((((((((((38*zk)-(21*zl))-(43*zs))+(17*za))-(10*zd))+(24*zo))-(17*(za%2)))+(130*zi))-(8*zb))+(38*zP))-(31*zR))+(21*zH))+(32*zw))>=0))
 (r76:(((((((((((5*zk)-(2*zl))-(4*zs))+za)+zo)-(za%2))+(18*zi))-(4*zb))+(2*zP))+(2*zw))>=0))
 (r78:((((((((((((7*zk)-(3*zl))-(6*zs))+(1*za))+(3*zd))-(1*(za%2)))+(25*zi))-(1*zb))+(3*zP))-(2*zR))+(2*zw))>=0))
 (r80:(((((((((((((5*zk)-(3*zl))-(6*zs))+(4*za))+(3*zo))-(4*(za%2)))+(20*zi))-(1*zb))+(6*zP))-(4*zR))+(2*zH))+(4*zw))>=0))
 (r82:(((((((((((((21*zk)-(8*zl))-(22*zs))+(8*za))+(5*zo))-(8*(za%2)))+(70*zi))-(13*zb))+(10*zP))-(12*zR))+(33*zH))+(13*zw))>=0))
 (r83:qen zP zd zg zzd zg1 zyy)
 (r84:qWP zzd zR zg1 zT zs)
 (r85:(((zR-zT)%32)=0))
 (r86:(((zR-zT)-((zR-zT)%64))<=zPay))
 (r87:((zg1%4)=0))
 (r89:zEH ze za zh zo zyy zg)
 (r90:zYa ze zo zd zzd zg1)
 (r92:(zs=(max 0 (-zoPhi2))))
 (r93:qn3 zzd zR zg1 zT zoPhi2)
 (r94:xhZ zl zo zzd zyy zT zP zd zoPhi2)
 (r95:qkf zl zo zg1 zzd zg zyy zR zP zd zoPhi2)
 :0<=(((((((((((((((0+(8*zk))+((-4)*zl))+((-6)*zs))+(3*za))+(4*zd))+(1*zo))+((-3)*(za%2)))+(36*zi))+((-4)*zb))+(6*zP))+((-5)*zR))+(2*zH))+(2*zT))+(5*zw))+(1*zPay)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(min (zdq1) (zth-zm))
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zmx6:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let zmx7:ℤ:=(max (za+3*0) (zmx6))
  let zdq12:ℤ:=((zl)/2)
  let zmx18:ℤ:=(min (zg) (zg1))
  let zdq19:ℤ:=((za)/2)
  let zdq21:ℤ:=((zR-zT)/16)
  let zdq24:ℤ:=((zX+zU)/2)
  let zdq25:ℤ:=((zX)/2)
  let zdq26:ℤ:=((zg-zyy)/2)
  let zdq30:ℤ:=((zR-zT)/32)
  let zdq31:ℤ:=((zR-zT)/64)
  let zdq32:ℤ:=((zg1)/4)
  let zmx33:ℤ:=(max (0) (-zoPhi2))
  exact uCkm (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=zU) (x7:=zX) (x8:=zY) (x9:=zZz) (x10:=za) (x11:=zd) (x12:=zdq1) (x13:=zdq12) (x14:=zdq19) (x15:=zdq21) (x16:=zdq24) (x17:=zdq25) (x18:=zdq26) (x19:=zdq30) (x20:=zdq31) (x21:=zdq32) (x22:=zdq5) (x23:=zg) (x24:=zg1) (x25:=zh) (x26:=zk) (x27:=zl) (x28:=zm) (x29:=zmx18) (x30:=zmx2) (x31:=zmx3) (x32:=zmx33) (x33:=zmx4) (x34:=zmx6) (x35:=zmx7) (x36:=zo) (x37:=zoPhi2) (x38:=zpi) (x39:=zs) (x40:=zth) (x41:=zw) (x42:=zy) (x43:=zyy) (x44:=zzd)
   wn2
   om5
   wqp
   wri
   wlh
   wvW
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zgi
   zas
   zjt
   zaL
   zkI
   zaD
   om2
   om0
   wvp
   zaI
   wtt
   om2
   om0
   zdC
   zex
   om2
   om0
   wlI
   zQv
   xjS
   wn4
   zXY
   zmu
   r5
   (wnt r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (ws1 r12)
   r13
   (om3 r14)
   r17
   (om9 r18)
   (wku r18)
   (om1 r19)
   (wxU r20)
   (zkD r21)
   (wjR r22)
   (wz1 r23)
   (wjo r24)
   r28
   (zlN r31)
   (zgp r31)
   (wyN r37)
   (zsV r41)
   r42
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (wvG r48)
   (wsd r49)
   (wnT r49)
   (wrE r55)
   (zkQ r56)
   (wuo r59)
   (zqv r60)
   (zRP r63)
   (ziM r67)
   (wtx r69)
   (by clear*-r73;omega)
   (zFE r74)
   (by clear*-r75;omega)
   (zBZ r76)
   (zQh r78)
   (by clear*-r80;omega)
   (by clear*-r82;omega)
   (zNQ r85)
   (xoz r86)
   (wpc r87)
   (qxn r89)
   (zBt r92)
   (zkZ r92)
   (zsK r93)
   (by clear*-no;omega)
   xje
   xbn
   wjV
   (by clear * -;omega)
   (by clear * -;omega)
   zcE
   om6
   (by clear * -;omega)
   qxC
   wsk
   om6
   zPH
   qnv
   (by clear * -;omega)
   wwu
   (by clear * -;omega)
   xy7
   (by clear * -;omega)
   zlm
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   xd2
   (by clear * -;omega)
   zZo
   zIt
   zcE
   (by clear * -;omega)
   (by clear * -;omega)
   zJh
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq0:ℤ:=((za+1-0-zm)/2)
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(min (zdq1) (zth-zm))
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zmx6:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx7:ℤ:=(max (za+3*0) (zmx6))
  let zmx8:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx10:ℤ:=(if 0<zg then 1 else 0)
  let zmx11:ℤ:=(if 0<zg1 then 1 else 0)
  let zdq12:ℤ:=((zl)/2)
  let zmx13:ℤ:=(max (0) (zth-zdq1-za-1+0))
  let zdq14:ℤ:=((1+zmx13)/2)
  let zmx16:ℤ:=(max (0) (zth-zdq1-zh-0))
  let zdq17:ℤ:=((1+zmx16)/2)
  let zmx18:ℤ:=(min (zg) (zg1))
  let zdq19:ℤ:=((za)/2)
  let zdq20:ℤ:=((zR-zT)/8)
  let zdq21:ℤ:=((zR-zT)/16)
  let zdq22:ℤ:=((zg1)/2)
  let zdq24:ℤ:=((zX+zU)/2)
  let zdq25:ℤ:=((zX)/2)
  let zdq26:ℤ:=((zg-zyy)/2)
  let zmx28:ℤ:=(min (zzd+zR) (zg1+zT))
  let zmx29:ℤ:=(max (0) (-zmx28))
  let zdq30:ℤ:=((zR-zT)/32)
  let zdq31:ℤ:=((zR-zT)/64)
  let zdq32:ℤ:=((zg1)/4)
  let zmx33:ℤ:=(max (0) (-zoPhi2))
  exact uCkn (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=zU) (x7:=zX) (x8:=zY) (x9:=zZz) (x10:=za) (x11:=zd) (x12:=zdq0) (x13:=zdq1) (x14:=zdq12) (x15:=zdq14) (x16:=zdq17) (x17:=zdq19) (x18:=zdq20) (x19:=zdq21) (x20:=zdq22) (x21:=zdq24) (x22:=zdq25) (x23:=zdq26) (x24:=zdq30) (x25:=zdq31) (x26:=zdq32) (x27:=zdq5) (x28:=zg) (x29:=zg1) (x30:=zh) (x31:=zk) (x32:=zl) (x33:=zm) (x34:=zmx10) (x35:=zmx11) (x36:=zmx13) (x37:=zmx16) (x38:=zmx18) (x39:=zmx2) (x40:=zmx28) (x41:=zmx29) (x42:=zmx3) (x43:=zmx33) (x44:=zmx4) (x45:=zmx6) (x46:=zmx7) (x47:=zmx8) (x48:=zo) (x49:=zoPhi2) (x50:=zpi) (x51:=zs) (x52:=zth) (x53:=zw) (x54:=zy) (x55:=zyy) (x56:=zzd)
   qcq
   qRG
   wn2
   om5
   wqp
   wri
   wlh
   wvW
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zha
   zki
   zdr
   wrT
   wqV
   zde
   wst
   zbl
   woX
   wqM
   wrx
   wqM
   om2
   om0
   zkA
   zzX
   zjD
   ziP
   qqt
   zhH
   zbE
   wxG
   wxy
   zwl
   wvp
   wtt
   om2
   om0
   wpE
   zdC
   om2
   zXq
   zex
   om2
   om0
   wyp
   wlI
   qOG
   qHw
   qRr
   qMu
   xo5
   zQv
   zIu
   xjS
   wn4
   zJQ
   (qKP r4)
   r5
   (wnt r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (ws1 r12)
   r13
   (om3 r14)
   r17
   (om9 r18)
   (wku r18)
   (om1 r19)
   (wxU r20)
   (zkD r21)
   (wjR r22)
   (zd7 r23)
   (wjo r24)
   (woW r25)
   r28
   r29
   (wrY r30)
   (zdl r30)
   (wrj r30)
   (zlN r31)
   (zgp r31)
   r32
   (wyN r37)
   (wzt r38)
   (zjg r40)
   (zbB r41)
   r42
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (zca r47)
   (wvG r48)
   (wwh r48)
   (wsB r48)
   (wsd r49)
   (zkS r49)
   (wnT r49)
   (wrE r55)
   (zkQ r56)
   (wx8 r58)
   (wuo r59)
   (zqv r60)
   (xJ3 r62)
   (wsy r62)
   (by clear*-r63;omega)
   (zRP r63)
   (ww9 r65)
   (ziM r67)
   (wtx r69)
   (by clear*-r73;omega)
   (zFE r74)
   (by clear*-r75;omega)
   (zBZ r76)
   (zQh r78)
   (by clear*-r80;omega)
   (by clear*-r82;omega)
   (wrO r83)
   (zkJ r83)
   (zKi r83)
   (xFY r84)
   (xZC r84)
   (by clear*-r85;omega)
   (zNQ r85)
   (xoz r86)
   (xgd r87)
   (wpc r87)
   (xgM r89)
   (qPH r90)
   (zBt r92)
   (jAo r93)
   (zsK r93)
   (xw0 r94)
   (qGj r95)
   (by clear*-no;omega)
   wsk
   om8
   (by clear * -;omega)
   xHW
   om6
   qvT
   wy4
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   zOC
   (by clear * -;omega)
   (by clear * -;omega)
   xbn
   qbJ
   (by clear * -;omega)
   zQ2
   qrp
   (by clear * -;omega)
   (by clear * -;omega)
   xDF
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   zQM
   (by clear * -;omega)
   (by clear * -;omega)
   zIt
   zFQ
   jeE
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   xvs
 ·let zdq1:ℤ:=((1+zm)/2)
  let zmx3:ℤ:=(min (zdq1) (zth-zm))
  let zmx6:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx7:ℤ:=(max (za+3*0) (zmx6))
  let zmx11:ℤ:=(if 0<zg1 then 1 else 0)
  let zmx13:ℤ:=(max (0) (zth-zdq1-za-1+0))
  let zdq14:ℤ:=((1+zmx13)/2)
  let zmx16:ℤ:=(max (0) (zth-zdq1-zh-0))
  let zdq17:ℤ:=((1+zmx16)/2)
  let zmx18:ℤ:=(min (zg) (zg1))
  let zdq19:ℤ:=((za)/2)
  let zdq21:ℤ:=((zR-zT)/16)
  let zdq24:ℤ:=((zX+zU)/2)
  let zdq25:ℤ:=((zX)/2)
  let zdq26:ℤ:=((zg-zyy)/2)
  let zdq30:ℤ:=((zR-zT)/32)
  let zdq31:ℤ:=((zR-zT)/64)
  let zdq32:ℤ:=((zg1)/4)
  let zmx33:ℤ:=(max (0) (-zoPhi2))
  exact uCko (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=zU) (x7:=zX) (x8:=zY) (x9:=zZz) (x10:=za) (x11:=zd) (x12:=zdq1) (x13:=zdq14) (x14:=zdq17) (x15:=zdq19) (x16:=zdq21) (x17:=zdq24) (x18:=zdq25) (x19:=zdq26) (x20:=zdq30) (x21:=zdq31) (x22:=zdq32) (x23:=zg) (x24:=zg1) (x25:=zh) (x26:=zk) (x27:=zl) (x28:=zm) (x29:=zmx11) (x30:=zmx13) (x31:=zmx16) (x32:=zmx18) (x33:=zmx3) (x34:=zmx33) (x35:=zmx6) (x36:=zmx7) (x37:=zo) (x38:=zoPhi2) (x39:=zpi) (x40:=zs) (x41:=zth) (x42:=zw) (x43:=zy) (x44:=zyy) (x45:=zzd)
   wn2
   om5
   wuv
   wrq
   zha
   zki
   zdr
   wrT
   wqV
   zde
   wrx
   zkA
   zzX
   zjD
   ziP
   zbE
   wxG
   wxy
   zwl
   wvp
   zaI
   wtt
   om2
   om0
   zdC
   zex
   om0
   wlI
   zQv
   xjS
   wn4
   zXY
   zmu
   r5
   (wnt r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   r13
   (om3 r14)
   r15
   (wjE r16)
   r17
   (om9 r18)
   (wku r18)
   (om1 r19)
   (wxU r20)
   (zkD r21)
   (zd7 r23)
   (wjo r24)
   r28
   r29
   (zdl r30)
   (wyN r37)
   (wzt r38)
   (zjg r40)
   (zbB r41)
   r42
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (wsd r49)
   (wnT r49)
   (wrE r55)
   (zkQ r56)
   (wx8 r58)
   (wuo r59)
   (zqv r60)
   (zRP r63)
   (ziM r67)
   (wtx r69)
   (zFE r74)
   (by clear*-r75;omega)
   (zBZ r76)
   (zQh r78)
   (by clear*-r80;omega)
   (by clear*-r82;omega)
   (zNQ r85)
   (xoz r86)
   (wpc r87)
   (zBt r92)
   (zkZ r92)
   (zsK r93)
   (by clear*-no;omega)
   om6
   om8
   (by clear * -;omega)
   xje
   qFn
   qbJ
   zP5
   (by clear * -;omega)
   wjV
   wui
   om8
   jfU
   (by clear * -;omega)
   qq1
   qnv
   zIt
   zFQ
   (by clear * -;omega)
   (by clear * -;omega)
   xy7
   xbn
 ·let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(min (zdq1) (zth-zm))
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zmx6:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx7:ℤ:=(max (za+3*1) (zmx6))
  let zmx8:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx10:ℤ:=(if 0<zg then 1 else 0)
  let zmx16:ℤ:=(max (0) (zth-zdq1-zh-1))
  let zdq17:ℤ:=((1+zmx16)/2)
  let zmx18:ℤ:=(min (zg) (zg1))
  let zdq19:ℤ:=((za)/2)
  let zdq20:ℤ:=((zR-zT)/8)
  let zdq22:ℤ:=((zg1)/2)
  let zdq24:ℤ:=((zX+zU)/2)
  let zdq25:ℤ:=((zX)/2)
  let zdq30:ℤ:=((zR-zT)/32)
  let zdq31:ℤ:=((zR-zT)/64)
  let zdq32:ℤ:=((zg1)/4)
  exact uCkp (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=zU) (x7:=zX) (x8:=zY) (x9:=za) (x10:=zd) (x11:=zdq1) (x12:=zdq17) (x13:=zdq19) (x14:=zdq20) (x15:=zdq22) (x16:=zdq24) (x17:=zdq25) (x18:=zdq30) (x19:=zdq31) (x20:=zdq32) (x21:=zdq5) (x22:=zg) (x23:=zg1) (x24:=zh) (x25:=zk) (x26:=zl) (x27:=zm) (x28:=zmx10) (x29:=zmx16) (x30:=zmx18) (x31:=zmx2) (x32:=zmx3) (x33:=zmx4) (x34:=zmx6) (x35:=zmx7) (x36:=zmx8) (x37:=zo) (x38:=zpi) (x39:=zs) (x40:=zth) (x41:=zw) (x42:=zy) (x43:=zzd)
   wn2
   om5
   wqp
   wlh
   wvW
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zbn
   zfj
   wyF
   zj4
   wyR
   zbl
   woX
   wqM
   qcx
   zOc
   wvp
   zaI
   wtt
   om2
   om0
   wpE
   om2
   zXq
   zex
   om2
   om0
   zQv
   xjS
   wn4
   r5
   (wtJ r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (wxN r11)
   (zke r12)
   r13
   (om3 r14)
   r15
   (wjE r16)
   r17
   (om9 r18)
   (wku r18)
   (om1 r19)
   (wrn r20)
   (wum r21)
   (wjR r22)
   (wzG r23)
   (wjo r24)
   (woW r25)
   r28
   r29
   (wrY r30)
   r32
   (wsT r37)
   (wzt r38)
   (wws r41)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wwh r48)
   (wrE r55)
   (zkQ r56)
   (qci r58)
   (wuo r59)
   (by clear*-r60;omega)
   (wsy r62)
   (ww9 r65)
   (ziM r67)
   (by clear*-r73;omega)
   (by clear*-r75;omega)
   (xDc r76)
   (by clear*-r78;omega)
   (by clear*-r80;omega)
   (by clear*-r82;omega)
   (zNQ r85)
   (xoz r86)
   (wpc r87)
   (by clear*-no;omega)
   om6
   zg4
   qlc
   wui
   wy4
   (by clear * -;omega)
   qq1
   qnv
   (by clear * -;omega)
   xje
   xbn
   (by clear * -;omega)
   zIt
   (by clear * -;omega)
   zcE
   (by clear * -;omega)
 ·let zdq0:ℤ:=((za+1-1-zm)/2)
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(min (zdq1) (zth-zm))
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zmx6:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx7:ℤ:=(max (za+3*1) (zmx6))
  let zmx8:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx10:ℤ:=(if 0<zg then 1 else 0)
  let zmx11:ℤ:=(if 0<zg1 then 1 else 0)
  let zdq12:ℤ:=((zl)/2)
  let zmx18:ℤ:=(min (zg) (zg1))
  let zdq19:ℤ:=((za)/2)
  let zdq21:ℤ:=((zR-zT)/16)
  let zdq22:ℤ:=((zg1)/2)
  let zdq23:ℤ:=((zR-zT)/2)
  let zdq24:ℤ:=((zX+zU)/2)
  let zdq30:ℤ:=((zR-zT)/32)
  let zdq31:ℤ:=((zR-zT)/64)
  let zdq32:ℤ:=((zg1)/4)
  exact uCkq (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=zU) (x7:=zX) (x8:=zY) (x9:=zZz) (x10:=za) (x11:=zd) (x12:=zdq0) (x13:=zdq1) (x14:=zdq12) (x15:=zdq19) (x16:=zdq21) (x17:=zdq22) (x18:=zdq23) (x19:=zdq24) (x20:=zdq30) (x21:=zdq31) (x22:=zdq32) (x23:=zdq5) (x24:=zg) (x25:=zg1) (x26:=zh) (x27:=zk) (x28:=zl) (x29:=zm) (x30:=zmx10) (x31:=zmx11) (x32:=zmx18) (x33:=zmx2) (x34:=zmx3) (x35:=zmx4) (x36:=zmx6) (x37:=zmx7) (x38:=zmx8) (x39:=zo) (x40:=zpi) (x41:=zs) (x42:=zth) (x43:=zw) (x44:=zy) (x45:=zyy) (x46:=zzd)
   zNI
   qcg
   wn2
   om5
   wqp
   wri
   wlh
   wvW
   wrq
   wog
   wnx
   wjO
   wjP
   zbn
   zfj
   wyF
   zlV
   zj4
   wyR
   wst
   zbl
   woX
   wqM
   wqM
   wvp
   zaI
   wtt
   om2
   om0
   zdC
   om2
   wyp
   zex
   zQv
   xjS
   wn4
   r5
   (wtJ r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (wxN r11)
   (zke r12)
   (om3 r14)
   r15
   (wjE r16)
   r17
   (om9 r18)
   (wku r18)
   (om1 r19)
   (wum r21)
   (wjR r22)
   (wzG r23)
   (wjo r24)
   (woW r25)
   r28
   r29
   (wrY r30)
   (wrj r30)
   (zlN r31)
   (zgp r31)
   r32
   (xcc r33)
   (zOA r33)
   (wsT r37)
   (wzt r38)
   (wws r41)
   r42
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (wvG r48)
   (wwh r48)
   (wnT r49)
   (wpK r54)
   (wrE r55)
   (zkQ r56)
   (wuo r59)
   (xzr r60)
   (zRP r63)
   (ww9 r65)
   (zfZ r66)
   (ziM r67)
   (by clear*-r73;omega)
   (by clear*-r74;omega)
   (by clear*-r75;omega)
   (xDH r76)
   (by clear*-r80;omega)
   (by clear*-r82;omega)
   (zNQ r85)
   (xoz r86)
   (wpc r87)
   (by clear*-no;omega)
   wsk
   om8
   (by clear * -;omega)
   om8
   (by clear * -;omega)
   xic
   zof
   xje
   xbn
   zlm
   xA6
   (by clear * -;omega)
   zIt
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om6
   jaz
   qq1
end ProximityPrize.SubmissionBinaryLower.uhf
end
section
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open ubP
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev zte:=(uBd 0x2107604a75861)
private abbrev zVm:=(s 6 11 5 0x702a1877110861)
private abbrev zTv:=(uK 0x8a4078434562)
private abbrev qeZ:=(uBd 0x220106264285d)
private abbrev zWo:=(uU 0x83294a08162205209d)
private abbrev qqI:=(d 113 (d 102 zTv (uIM 0x5df0dfa6cad2447ebf4d835ede75913ef26be085b9325606418be4041d2c5f21d6577bafeff25b95a4c3130c83232c869)) (uLA 0x7e1fca395728f5d8fde2c3787ecdd7a2781285d3061761d5074bd9cc7c55e4031c1423b9119))
private abbrev qlw:=(uBd 0x220105e64285d)
private abbrev qpz:=(uP6 0x5d1e7434d3a2e0c4f274d7c01e3c05a5c32ed5c49)
private abbrev qpB:=(uDi 0x82a14191038245e)
private abbrev qxa:=(uHW 0xc041868c47505781ae)
private abbrev qBY:=(uA7 0x8420984aa)
private abbrev qec:=(uVW 0x3f24ec7c70e826e4e52802e9a4990400ac55cff57c121)
private abbrev qhq:=(uAU 0x814150b549a1a53655212041)
private abbrev zZi:=(uB 0x5ad0487)
private abbrev zTI:=(uAW 0x8ae81c4209c)
private abbrev qto:=(uAc 0x200a54c9448ead)
private abbrev qq3:=(jU 6396451 0xbecfd7e4fae87e33f665d2724711f27d553e2abc1e25c702e70f22fbb39260d2043850f9ff1)
private abbrev zYL:=(uAF 0x6308f5824506d52a)
private abbrev qe7:=(uAW 0x8ca8044409b)
private abbrev qfA:=(s 6 12 7 0x20890b418242407434060)
private abbrev qsl:=(uRK 0x82e021602d110230950987424)
private abbrev qtc:=(uSs 0x1e278d7ee33eed9c8bcf6518ba14eed10912f4ea724271f21eaa4ef4f26408957949d)
private abbrev qdT:=(uHo 0x59e32fce33eaed9e56799235414eee842225f4e538904ee5a477a7c8c8087abe4939)
private abbrev qeJ:=(jU 6365839 0x41256c8c70e82ae4e1e5789c2914f3fd800521)
private abbrev qmT:=(jU 6361869 0x13477e6e7000f46f91f1588494362d)
private abbrev qoR:=(uG 0x14086180eb2a)
private abbrev qCI:=(uFU 0x737deeefbccb57cb22ab861cff4319df3c7850049c29c9ecdabe9b0)
private abbrev qql:=(uHo 0x9dbfbdf23bfb2b3cc91a90a97fa0d25166019f94e5485edd1517a7c9084a021d7af1)
private abbrev qyb:=(jU 5345936 0xfa49438af5a783ea915c93a6274106d55578)
private abbrev qe9:=(s 6 12 6 0xe0bc0c1dc218708061)
private abbrev qyG:=(s 5 11 15 0x97100a10a2a82680d0522c3888010504008c15080)
private abbrev qtl:=(uNg 0x22cd0d35e4e9525cb7401710179d)
private abbrev qL2:=(d 84 (uRb 0x65fa8befbcb97da98070410d4f8531b7065292b4ca8ca06462760bd04ac7886b06b0918518cdfba9f72878fac1) (d 16 (jU 8552984 0x3e7fb0ce2574f80ea7da3c9f0bc470bc3119c512bec6126d1999f399e622304cb) (d 110 (uDG 0x41e150123400948443208861321055026142084970724848421b) (jU 7471641 0x1e7f5238a78a3a780d5868e4f0b88c2e18198a0b863a2ec015f9d3e6050b231))))
private abbrev qLD:=(jU 6431385 0x2fd3f7f6231b22f05028840a42053b511184168a634c6c36873291468f1f61)
private abbrev qtr:=(jU 7442977 0xfc7f0fe3e9d971f58f179924561fbcab0796381745463ab5f47e769864c003c203f936b9)
private abbrev qdN:=(uMg 0x1fbf7fce8e4bdaf9b0b52f7432dac6c2d9c089569cd092fae7f7ec4c51e2811a92af979)
private abbrev qAZ:=(uCk 0x7df7f9a34bcbea2972f214d249fa91f4917a6d34bd67efa49469a26925e5d)
private abbrev qjf:=(s 7 11 7 0x46a2988910220045a01)
private abbrev qx4:=(uCu 0x213830437604a7352a)
private abbrev qsY:=(uAc 0x8fcbc6170b12a)
private abbrev qAC:=(jU 5284498 0x1f24d8f186825c9918b498225c054559fd3f101)
private abbrev qIV:=(uBS 0x8b85119928)
private abbrev qEw:=(uN4 0xfd9cb91ecf9c353edacd079c70c71c479887d6e5a9c753e389798063ddf1)
private abbrev qcW:=(uBB 0x9fb392cc4d3e661340027dabda7c4da63309a4cbeaf2a92412108447f98cc49b8e41)
private abbrev qSJ:=(uLE 0x7c7ef33a99477712814828b01065a7dc4a4215a65ae59672eadbe5f29a9cfdc560b3)
private abbrev qFp:=(uCu 0x2024221810a078d060)
private abbrev qk1:=(s 5 9 5 0x10f790a1ec37)
private abbrev qiE:=(uCu 0x2074010e79d0570054)
private abbrev qDT:=(uE 0xaf465b4049)
private abbrev qoX:=(s 6 11 6 0x2603c00a12546b220)
private abbrev qu3:=(s 5 10 11 0x21a785c2705c279dda40444111cf)
private abbrev qU9:=(uM 0x451ea57)
private abbrev qMC:=(uJB 0x23632740b51833)
private abbrev qXW:=(s 6 11 6 0x12138454445ce5cd3)
private abbrev qSW:=(uAW 0x88c80045092)
private abbrev qsS:=(uK 0x4380c1676393)
private abbrev qUN:=(jU 5347869 0x3f5f7e9aa5c3833e882d7e042b04de2b4262738f02148fd48124ca71f261)
private abbrev qTb:=(uFf 0x9f5e9e524a7e066e126605a2d04c1742cd88b493963602124772131291b476461)
private abbrev qBs:=(uDh 0x10dcfcfcde3856b3)
private abbrev qSl:=(s 5 9 4 0x8c8f9122a)
private abbrev qx3:=(s 5 9 5 0x1107b889e82d)
private abbrev xlf:=(s 5 10 5 0x281634fb45c2d)
private abbrev zvt:=(uBd 0x3014ae1710d49)
private abbrev zB7:=(s 5 9 5 0x1c2663ee2e2d)
private abbrev zCr:=(uJB 0x22c237d3ad24e3)
private abbrev qc0:=(d 87 (uA2 0xfb7ebe533ca48609839e3fc22054c71824ba69a6a0) (uOT 0xf39fbf149a79490c2684199ccfe60e208d526333f2a5d1d241049b1b))
private abbrev qdb:=(uDv 0xfe9f2ccf96443a11e09ca71cff85203c79730010a74766cf900)
private abbrev zXP:=(jU 5347861 0x17ae941971204aa016db522c12346cb75fab93a6db)
private abbrev zWr:=(uDi 0x8260c1a90912203)
private abbrev zRi:=(uFB 0x3be5c23e6268f3128874426a029b8a542246109f94c91c8c064502bbc4e66ab430)
private abbrev zZq:=(uDh 0x45846e370bd1d696)
private abbrev zFi:=(jU 8520091 0x1ff7faf133f1303115317335723204f171518082101676b031313680)
private abbrev zFp:=(s 7 8 3 0xc28095)
private abbrev qmc:=(uCM 0x576ac5121688da21)
private abbrev zZR:=(uBS 0x849f742062)
private abbrev qKk:=(uBd 0x2187684975c62)
private abbrev qqw:=(uBS 0x848501a529)
private abbrev qhz:=(s 6 7 5 0x5581ba055)
private abbrev zsd:=(s 6 11 12 0xb0640488aa050c90940a5479610025ac1)
private abbrev qLm:=(jU 5348234 0xfc2f053f0ec811a07fc7831)
private abbrev qQ1:=(uIJ 0xc3d09288049a050101)
private abbrev quc:=(uAc 0x26c4235908844e)
private abbrev xiP:=(uDP 0x66083f07f363e59135e8a8e47477073ba33c08f4470a2f4f68d15cff1)
private abbrev qHf:=(uBS 0x894674345f)
private abbrev jJU:=(uMQ 0x1fcfc7f1fcf9c4c391e8fb43dd8b0f05f4bc9f200883b)
private abbrev xxa:=(uBS 0x801201f464)
private abbrev xEN:=(jU 6365838 0x7f1fc5893e75208169ce7ede0810e)
private abbrev qwF:=(uAW 0x8c681c4209d)
private abbrev quA:=(uAW 0x8be8044409c)
private abbrev xKI:=(jU 3185419 0x3f1c6a242de127c10ae1)
private abbrev xGB:=(uAV 0xfefa9a6e9b7ba34b9bcc30ebd4c8f0c50c989e1a66f5b7c6ab49a9a7863264cccdd)
private abbrev jIz:=(uBd 0x225104654345f)
private abbrev jli:=(jU 7482127 0x2f02297f47e4130e441084f41d0101d7c3622924f5)
private abbrev xEt:=(uBY 0x13eeebebdb7e4b27990322fa405e7e6464c42456f40c7e4e8bd3d4afca7a2f2a9292a6a7)
private abbrev xAx:=(s 7 13 6 0x1c20402e29820c70e415)
private abbrev jaZ:=(uBY 0x27ddd7d3f7e4af817990322fa405e7e6464c42456f40c7e4e8bd3d4b7c97a2f2a9292a6a7)
private abbrev xL6:=(uEC 0xc196)
private abbrev jHK:=(uBd 0x21213c401a529)
private abbrev jsU:=(uHV 0x2098444c110401910440464)
private abbrev xFr:=(uDi 0x8444211c531612b)
private abbrev qIO:=(s 7 13 9 0x104a7018819b00d91747b00501828f)
private abbrev xzq:=(uET 0x4fd79f9fa99378de7434a5583455f4994dd6889061fe1bfdfafea29cd10ca7)
private abbrev qZV:=(uRL 0x11c40511a8282b0c831548b1044c)
private abbrev jHI:=(uFf 0x183fabf8ea7e9c1d4dd487a3d8b9882a3b1327928ca4893cf5771b27562629125771)
private abbrev xvV:=(uKe 0x1f995c5e3c1ac271401f998)
private abbrev jl1:=(d 85 (jU 9671326 0x53f5f78dfda7cbe21a6e36dfadc8f783612390f1ec46cd904670d43091c91bb03dea5b70dc3c39fed0a44c9926139) (uMz 0xd7d723c8fd6bc23cad46368fb19199e420bb8af1ef8d825133ad560bb8b5750f5c048d3b8c467e100910e2e3e29))
private abbrev jvQ:=(jU 5313185 0x3e980f1f4f268d9ea37a01b2eac2118805c586c6b284c3b421e89b6084284479)
private abbrev xxQ:=(uJB 0x224e37ebe050f0)
private abbrev xkn:=(uCu 0x20e134421a90111096)
private abbrev joX:=(uRD 0x9f299a45e6e068fcc31129a9b89a6a036979a29ede60c3a7dcd71fa662f387)
private abbrev jt9:=(jU 10689173 0x5e74f8933445e6e0691e205e70d4dc4d3501b6186053d5e69ebccaf34fdcc91fc278f)
private abbrev xEU:=(uFs 0x107f4f)
private abbrev jwJ:=(s 6 7 5 0x5481aa04f)
private abbrev xKe:=(uAR 0x2020434894)
private abbrev jkc:=(uBp 0x2f968c7e7c332f7a7227c99053e1af2e24491773ed8fca1c88)
private abbrev xHQ:=(uMB 0x1b40f01f9c08e0a8443796ca31a8be4190f0)
private abbrev xKV:=(uMl 0x1ff3e2b23a3c068e7639940e830126ca6bb420914a8ef47f92c36fe40)
private abbrev xuL:=(uDu 0x5f3a63f3e30c8bd1f324c7ac853e351e8792248af9fd968a1c88)
private abbrev ju5:=(uAg 0x138e7e3f14c8b47c0701c0bfc485a85b8cc533bcc103d8af0dada5690c0301a577cd9f39a66af)
private abbrev jnk:=(uU 0x80c309a42354048856)
private abbrev jIv:=(d 108 (d 111 (uBS 0x809137f859) (uC1 0xff1f27c31f9f0c8e438fcb120ac3af2e24491a48e7f315e9a1c88)) xKe)
private abbrev xEI:=(uAy 0xe0e43abf0d9)
private abbrev xzv:=(uCt 0x11d7132c80296e9108ece)
private abbrev xB7:=(uAW 0x8a082442094)
private abbrev jCr:=(d 116 (uBS 0x8005a1cd24) xB7)
private abbrev qWB:=(uNR 0x5dfebbf5766666bbe2ec4bbf5a81c59bb5a3023777645a016df6176a7168e2d03003006a07afdda5d8467aef2bb77)
private abbrev xar:=(uK 0xae514155414f)
private abbrev quS:=(uAW 0x8b080045893)
private abbrev qNc:=(uFw 0x18f6dfc7efe7f63cfa7befb46d424f439f5e4d292e6cb381c180607a4f927ceec7bdfbfd9b9e5b24de0e4c1309f18)
private abbrev xGM:=(uBd 0x2078507342c58)
private abbrev jgw:=(uG 0x184e393b66e4)
private abbrev xxm:=(uAW 0x40f050473ca)
private abbrev xvO:=(d 117 (uGQ 0x11f847d3d69131911e621121ae100534f08c4902061af0a685326130fe3f6f8a3d0e60) (uag 0xd788f4eb48f621e348f62223e40534e13148201b359b29c534c4caf1314f4330))
private abbrev xLU:=(uag 0x8f9f47cb48f621e348f62223e40534e13148201b359b29c534c4caf1314f4330)
private theorem xt7 {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) -> False) (r:known c (follow g i true) -> False) (h:known c g):False :=
 (choose h i).elim l r
private def VH5 : RArray Formula := (b 72 (b 36 (b 18 (b 9 (b 4 (b 2 jV4e (b 3 zMw (l (q (wf0~zrU~wlk))))) (b 6 (b 5 (l (o zRt (q (whp~znR~wok)))) (l (q (whF~wlk~jV4)))) (b 7 (l (o (q (wgG~jVD)) (q (wgG~wok~jV0)))) (b 8 zD1 (l (q (a (wfR~wok~jVB) (v 8)))))))) (b 13 (b 11 (b 10 (l (o zTF (q jVp9))) (l (q (qVM~wuu)))) (b 12 (l (q (wgH~qkn))) (l (q (wgH~zrU~jVA~jVa))))) (b 15 (b 14 (l (o (q (wip~qYi)) (q (a (a (wip~znR) (v 8)) jVy)))) (l (q (wgW~jVA)))) (b 16 (l (q (wgW~wip))) (b 17 (l jVqA) (l (q (a (wh6~wzm) (v 2))))))))) (b 27 (b 22 (b 20 (b 19 (l (o (q (wkY~zpY~jVH)) (q (wkY~jVw~jVP)))) (l (q (a (wia~wpe) (m 4 wzm))))) (b 21 (l jVqB) (l (o (q (a (wnS~wlm) (m (-4) wzm))) jVqC)))) (b 24 (b 23 (l (q (a (wgN~wok~jVB) (v 8)))) (l (o zNv (q (whJ~wlk~jVD~jVA))))) (b 25 (l jVhb) (b 26 (l (q VKK)) xIk)))) (b 31 (b 29 (b 28 xWl (l (q (jVu~woj~zZp)))) (b 30 jBW xQt)) (b 33 (b 32 (l jVhB) (l (q (jVu~woj~qDO)))) (b 34 (l (q (a (a (a (k 7) jVz) wkz) qAe))) (b 35 (l (q jVpD)) (l jVpE))))))) (b 54 (b 45 (b 40 (b 38 (b 37 (l jVpF) (l jVpG)) (b 39 (l jVpH) Xgh)) (b 42 (b 41 XjB (l jVpI)) (b 43 (l jVpJ) (b 44 (l (q VQg)) (l jVpK))))) (b 49 (b 47 (b 46 woe zpo) (b 48 (l (q (a (a (a (v 8) jVa) qWA) ws0))) (l (q (jVA~jVy~zuL~wrs))))) (b 51 (b 50 (l (q (wlk~wjH~wt1))) (l (q (wok~whZ~wsb)))) (b 52 zgQ (b 53 (l (q (jV4~qeF))) (l (q (wfP~jVt)))))))) (b 63 (b 58 (b 56 (b 55 (l (q (jV5~wf0))) VMA) (b 57 XmH (l jVqE))) (b 60 (b 59 (l (q (qgP~wuL))) (l (o (q (wlk~jV4~jVD)) (q (wlk~jV4~jVA~jV8))))) (b 61 (l (q (a (a whF (v 8)) jV7))) (b 62 (l (q (a (a (a (a (wjH~jVz) (v 8)) (v 2)) jVV) (v 1)))) (l (q (wlm~wjc))))))) (b 67 (b 65 (b 64 (l (q (wpe~wgW))) (l (q (jTk~wmg)))) (b 66 (l jVqG) (l jVqH))) (b 69 (b 68 zoO qo9) (b 70 (l (q (a (v 3) jVt))) (b 71 (l (q (jTk~wmr))) (l (q jV4f))))))))) (b 108 (b 90 (b 81 (b 76 (b 74 (b 73 (l (q jV4g)) (l (q (wkI~wjH~wt1~jV3~wf8~wmr)))) (b 75 (l (q (wkC~whZ~wsb~jV5~wgA~wtK))) (l (q (a (a (a (a (a (v 4) wjH) wt1) jVP) (v 8)) jV7))))) (b 78 (b 77 (l (q (a (a (a (jVY~whZ~wsb) (v 3)) jVA) jV8))) (l (q (a (a (a (a (a (v 7) wjH) jVz) woj) (v 8)) (v 2))))) (b 79 (l (q (jVF~whZ~jVu~wkz~jVA~jVH))) (b 80 zMC zq7)))) (b 85 (b 83 (b 82 zxJ zu9) (b 84 (l jOG) zlT)) (b 87 (b 86 (l (o zsT (q zpY))) (l jVon)) (b 88 (l (q (jVz~jVd))) (b 89 (l (q (wrs~jVj))) (l (q (a ws0 (v 0))))))))) (b 99 (b 94 (b 92 (b 91 (l (q (jV5~que~wjH))) (l (o qT5 (q (jV3~qfh~whZ))))) (b 93 (l (q (wkz~zpY))) (l (q (woj~wzm))))) (b 96 (b 95 (l (q (a (a (a (a (a (m 15 jVt) (m (-20) woz)) wf8) zy3) zuL) wgF))) xSP) (b 97 (l (q (jVz~wkz~zDO))) (b 98 jiE xF9)))) (b 103 (b 101 (b 100 VXk (l (q (qDO~wps)))) (b 102 (l jV4h) (l (o jV4i (q Xn3))))) (b 105 (b 104 (l (o jV4j (q Xn3))) (l (q (a (a (a (a (a (a (a (a (m 17 jVt) jV5) (m (-20) woz)) wf8) qHV) FTm) xTo) wkz) jV7)))) (b 106 (l (q (a (a (a (a (a (a (a (m 7 jVt) jV5) (m (-7) woz)) (v 8)) qpI) wjH) wgF) (v 2)))) (b 107 (l (q (a (a (a (a (a (zd3~jV5~wpz) (v 9)) qw1) jVH) wps) quT))) (l (q (a (a (qUZ~zQ5~wpz~qoz~zNE) (m 10 jVI)) (v 2)))))))))) (b 126 (b 117 (b 112 (b 110 (b 109 (l (q (a (a (a (jV2~zib~jV3~woz~wwG~qWA~jVA~wgF~qpK) (v 2)) wtB) qMU))) (l (o (q (jV2~woj~jVn)) (q (wkz~jVZ))))) (b 111 (l VSA) (l (o (q (a (wlk~jVD~jVA~jVJ~wjH~jVz) (v 9))) (q (a (a (a (a (a (VeF~jVB) (v 8)) jVG) whZ) jVu) jVC)))))) (b 114 (b 113 (l (o (q (jV2~woj~jVn~jVq)) (q (wkz~jVZ~jVK)))) (l (o (q (wh9~jV9~jVm)) (q (qoh~jVX))))) (b 115 (l (o (q (a (zTT~jVM~jVR) (v 6))) (q (a (a (a (v 5) jVo) jVU) jVQ)))) (b 116 (l FH6) (l (o (q (a (a (a (a (a (a (a (a jV0 (v 5)) zJb) wf8) wjH) ws0) jVz) jV1) wmr)) (q (qin~jVE~zAd~wgA~whZ~wrs~jVu~jVt~wtK)))))))) (b 121 (b 119 (b 118 (l (o (q (a (a (a (a (a (a whX (v 8)) wjH) ws0) jVB) jV1) (v 2))) (q (Xaw~jVA~whZ~wrs~jVD~jVt~jVH)))) (l (o (q (xVC~jVV)) (q (wfR~jVs))))) (b 120 zMV (l (o (q (a (a (a (a (a (a (k 1) wf8) qWA) ws0) (v 5)) jV1) jV7)) (q (wh9~wgA~zuL~wrs~jVE~jVt~jV8)))))) (b 123 (b 122 (l (o (q (qcQ~woj~jVn)) (q (jVf~wkz~jVZ)))) (l (o (q (xJx~jVD~whr~jVA~jVV)) (q (a (a (jV4~jVB~wfR) (v 8)) jVs))))) (b 124 zjV (b 125 (l (o (q (a (a (jV0~jVD) (v 3)) (m 5 jVL))) (q (a (qin~jVB~jVP) (m (-5) jVL))))) xr7))))) (b 135 (b 130 (b 128 (b 127 (l (o (q (zUP~wkz~qAe)) (q (xPK~woj~qDO)))) qqa) (b 129 jVkO (l jV4k))) (b 132 (b 131 (l jV4l) (l VRp)) (b 133 (l FHL) (b 134 zIH (l Xav))))) (b 140 (b 137 (b 136 (l jVpL) (l (o (q (a (a (a (k 4) jVA) jVH) wiq)) (q (a (a (a wpB (v 8)) (v 2)) whX))))) (b 138 zh9 (b 139 (l jXp) (l jV4m)))) (b 142 (b 141 (l jV4n) (l (o (q Vss) (q XcD)))) (b 143 (l (o (q (jV2~woK~jVu~woj~jVn)) (q (wpd~jVz~wkz~jVZ)))) (b 144 (l (o (q (jV2~xpI~jVu~woj~jVn)) (q (xfh~jVz~wkz~jVZ)))) xRG))))))))
private def wd2:=tree85 d (rL8 [zte,zVm,zTv,qeZ,zWo,qqI,qlw,qpz,qpB,qxa,qBY,qec,qhq,zZi,zTI,qto,qq3,zYL,qe7,qfA,qsl,qtc,qdT,qeJ,qmT,qoR,qCI,qql,qyb] zte).get (rL8 [((fun t=>jU (t%268435456) (t >>> 28))),(uRD),(uBj),(uEI),(uIP),(uPA),(ubE),(uFo),(uA9),(uFp),(uOe),(uZd),(uVT),(uQJ),(uT4),(uMU),(uFJ),(uUB),(uVw),(uBw),(uGd),(uCu),(uRV),(uUW),(uC6),(uLP),(uJv),(uRL),(uG6),(uGO),(uIr),(uN4),(uOQ),(uCl),(uGw),(uB3),(uIE),(uG5),(uMV),(uQi),(uP9),(uJx),(uLZ),(uRC),(s 6 8 11),(uA2),(uZ8),(uQX),(uXR),(uG3),(uA1),(uTM),(uH7),(uE8),(uNw),(uaf),(uG1),(uAY),(uBU),(uCE),(uWq),(uHn),(uXH),(uI8),(uah),(uYB),(uDX),(uOM),(uWO),(uIz),(uaN),(uUP),(uLX),(uNd),(uTk),(uOl),(uLn),(uHK),(uFC),(uKP),(uTm),(uAW),(uTT),(uJd),(uCZ),(uMn),(s 6 12 7),(uGl),(uB1),(uN7),(uWM),(uNN),(uCK),(ua1),(uSI),(uF9),(uCg),(uDg),(uK),(uGR),(s 6 12 8),(uIK),(uT2),(uQp),(uIs),(uMo),(uQe),(uMs),(uJo),(uSs),(uNG),(uTj),(uBZ),(uFu),(uBG),(uHo),(s 4 12 27),(uBC),(uGM),(uCp),(uBE),(s 6 12 5),(uGF)] ((fun t=>jU (t%268435456) (t >>> 28)))).get ((fun t=>jU (t%268435456) (t >>> 28))) 8 5 7
private theorem uCoM {c:Context} (h:known c (follow VH5.get 79 false)) : False :=
 Gap74.udq (d 66 (wd2 0x329b5f04cca2f370340d23c4179a7ee269a80da1060a747bccde70fba12469a67ae1f01e059cdaf84cd45edd1a0d23885e69f72687a81b1320c29d1de6de6cf723251a1e99eb09312941140702da700f8d8f159ca70ce04d3b03d3922d6204e426c1038f4c7d392413a6701e32403858fd7849914b0980385020d) (d 109 zte (d 112 zVm (d 21 (d 16 (d 102 (uBj 0x1f85e53b3e5b2f44c734f3f6871045c52cbccedc8529f4f66be54c87) (uEI 0x1f0993d9e50553448bd3cf29c1a1e2296f0853a18cf5f4d392487)) (d 4 (wd2 0x34a865371f2b94cf4e040ad2817cfe24d03460892de285390d3fe7e458a712224bf4414668784301dd4a23ca49f3e465881449e2484917872c800131848d481e026dd10132a488929314dcc909e1627e93dfc9124e65a124244491e5012319ca71e524f9f232c40a24f124248bc396400098c246a4097326dd10132a488929314dcc909e1627e93dfc9124e65a124244491e501231a0a722aafda326e1f0d8bbaaf8343e59d0e940105aa69826c0812be7ef147020208e54031007f6e7cae533d3816a502f85389340d18224b78a14e4357fab14e244497e8828cd0e87e03b91d426b8df24cd65e29533ea01724c931d08f300559352e481366d9a2fa5cd468c9a3d0660c334442600e21a3cc530240806330904a05860189801013e2fc9f92726de06de4a0e27e4fee3d107143328571a4d220555fbe960e268690508fa1a5202492ea26e3287e4f94e4fc3e30d4bbb30bc3e712e87c4e02d6f8c288d711efcfbfc4794f308f2d1f21e418468844f01cab9198eaf3493f3e632e206693e64c24c5e4cddd008742123ce119312470d4266a4a4dca4c6898db882818cd27efc9892799746e04836e26e479506e31c48f227cbf28cb53e59133ee2178e5d6504d78a0600b891abd3d8f168c11b268e5c72e00c334402400e6594ea6e3f2bca73e9e0606b6461665a7898d93a27044ab7c584dca367fe7e62e29e2811a92afd88310d1009c03f9a49f9f3197103449f1261262f266ee8043a1091e708c9892386a13352526e526344c6dc4140c67e93efe4c493ccba370241b713723ca83718e447c420a854a2902224d0f0102220a8212a9204443b70aaa9d4e23edf87e4f87e39ff2e73d9d6dc34e6d1c9253e6076a67f3b1e3d100345453740fc7f660d9d4fa36087e2e8993cbf30c0cbc8d3f1919e3964cbd031d685b608110519110c5f990115922f6553ce5fdf1db775082102208f400818da3b8922b666389d44daf17c9334fe9435e8882e5194748d40569552e5a5220c8be7425cd4a94aa3d0a6218de45f87dca2f3d4133680e4f9270513c9f0942279c9f67af16e55744c3519dc9f5fa8d65cfad11e7ea392e97be8c5da65f9a180b92697e9d9e59364da68cb9d70208be35987ce3d245e7248247fb0c04cfa7d179c921e704ced32989e23f3918a89239255f118a638238ae3f1bdca6b384e09b2626d8d827142ca1749fb104ea2108b38d8863a11a759c0b2244f14d04410844731c18e97b02d89e82660dfb4fc9fecff2f83ea4ba542ff9e7f97cef0fd522496ff37f8e4e53f3fe3864f8ee29fc49122491cbf1298ac1fb707eb7a8e9f9fe4cdfa915f3f9750e411854c5ebc715f3993f4e65ca3a6a4d932f3744311d9437ed3f27fc3fc3e0fa92e950bfe79fe5f3bc3f548925bfcdfe393957cff8193e3b8a7f1244892472fc4a62a87ee2123385f539e13b69fce1cbb7a44d5bbf65c788536dd62f6d9acad3efef73653a6c18b759323d1a3c18848845201de2fbe3c5934e5c39b8f6842c77f4ba87371d82ecd42ba4699ab71e20459b27020c76142346233c188488c5501cdf84fcff4fe07d9475042ff9ffd5f83f54007c502dfe6ff074e0bfff006c9fc4047c5012047be104c510dc4b28dfb44e4f3cfe07c0facb29e150e7ff13e6bc1fa920e62496a19a8712afff40647c5b8a2784909112474a094c580bd986fda27279dff13e07d6594f0a873ff89f35e0fd49073124b50cd43894fffa38323e2dc513c248488923a504a62c85f5fb3c7268eff87f07ec26e857c499cf1ffbbc3faa6020729964ccc99c9a87d3faff02647c6b89e3c4c8989323cd09a62f84e4f) (d 117 qpz (d 115 (wd2 0x1c4826e31063c1e4aa1246c42311e20462201882493b38fb1f4687a84667a00ec73f908711e48763a5e318fc75fa441426a6c3701c4cfe77e26272792c8a71e920aed3d5c2423d8fd224ae6e260013d2e3398ffe5f8a4044547c34cebe0bdfe8fd70ea9d503f3d8f224d21453e499eb53a392e347a44854427f10f1173b2888e3e2fba9cab2f4441728ca37842a1494a9d12e489a54aa1c8102e6a54a54bf444143c8e3e2fba9cab2f4441728ca3787aa1494a9d12e489a54aa1c8102e6a54a54bf444143f0a4cfc5fbb4f2b2035f4460bca3947beaa00b656421a25e712cad0e625e6d2d2cad852c44841d4424e4efc89e1e693f4a7e02623bde8915c2432ec8eefe6694224d1df23ba391046293f1de1008ae91138ef670fc0b5fd0fac353e8581e7e2ca39a29e0017228f28eb7c71d022e420bf88767ffe79b3f1fd3364fd59b678ac2f7cbdf92a4c82ba45cbc30e757fab30609db26495d244bec8927b89393bf227879a4fd29f80988ef7a222d7090cbb23bbf99a50893477c8ee8e44118a4fc7784022ba444f3bd9cfc6591f43eb0c533e8581e7e2c8f39a29e0017228f6adf1c7408b9082fe20c2353c2180eb63f17e6c6d3cad97d1182f363664e7d54550811c92979b123b730302f368448e4888bf62249cea56b90481a663c88fb98afc17d8462a8f31088bcd1e88208e569f13703d0a11058c548e4291168fdae05f2b588c46291258c4a2d1089c4420a689c6701c8160284c441b10340447124401441c37ca78f85c0decca31310cf654068d1bda0d4a0182826231358c2d1a12cd60a734518b44c862a0988ccd03198420a68945e01d57e7f8df06fed39373e6e87c7efaa908c4a7f7710de5c3814fa6e8d53792927c24709b78f7f0abed5971b2de4dc99b828253e9ba540385c8bce11e6e42d048988001d44cc793fcf9a39918f3faf0f291e7fae0a6ffcc4bc7c00c999d3fbe53900e3d02a6afde5e667cffba14489c6ba93fcbc6fda4b65ff2da3c7b7ea46eff41b936cb7d3bd6e4d130f28d2694bb354ee5b3edfbd8662264d9148cf7745aa787c7d0cca932564091710a4f164904c692cd25110270f4e96a4530839410b88403bc1e4cc7caf973d8973e141df1d2d8f972d3df1e08f09bf999f3f729050921b0e00738baf9e27cf92e5eca51e9f70277c85f27109c94f7c9d41c3d0dbb3724ec9f4fbc9c273949128c752953af818fc4bcd8e60936395f824f982e2185ca87d6135d70478203644d18ec71e49d7e50918c04eb04b172a7c4d729a13184d44662fc4f83e363c56754d3b03d3927d6204e426c5037f4c7d392433a4f11211c2c7ebc24c8a504701d9927c4fe3d38bddf5382ee4c0936aa93b725de384d89c727aa0d80a0502a1e284f33ca4f6efafe267952ae291522c96ea2424150a08231207048bc0915e41) (d 13 (d 110 (d 114 (d 81 qeZ qlw) (d 84 (d 118 zZi (d 116 (d 81 (wd2 0x3b33171ba3f84f3f3f89c0ea9eebe7cbc671f81c5ea1249a79bf3be6e49effe4b47383893e240e6924afdc41ca68845901c4f33f93f0633d34f99a801ded5f1dea7f5de521847e9d9cbacbfc7409ea570cef3049196743a7d2ea3f489e45853d98b6790fabc38a6794153c826c3e6289e2148e992512694899f451d104d24bf0874a3a9239b84c13cfcfe2703adc6e070b3974f89c6e4f4729dc6fcd9cb9ffd1c047140a7c2814ca456f1353f5b28062fdd07e1a9f2c81af244a2f4641f8bc512b1e9a73c68824f0bbb369429d2abfc4421bded3fcf99e50f88d51f31b34e5114917f877b5fc6a257c7d0d2f2479c84f24be3688fcf8c1700c1308d340d0f42d17cb722f89efd1df93e4b83e1a9f2c98b14e48a45ecfc5e28d23c33e78a1247e7d8b169021c285f622326ffc9396f10e17c9fb7f3e4e6de57c7861c6f8e6de8fe3e9b79df3871be3a1fe42f1415f9a1a7a5ade2825e11) (wd2 0x1e4cc3b0fd9cb9e67cb06a7db185d73625c31f8267c5b9627974fb1625e3046c997f887cef9d7ecbd8dc509c927b75f3d61d622e40e0ebedfd6363c4ef3d62d8e3ac497e891759a7799a72f2b13be7fac7ac50de7586c1f597597c9bc8deeba916c76713d9e8fa82048f937a387fbefc9979f666f9d497279e7a5e1ae73aaf84e61c38575c53e974ce4e7e3189939993e0e0fe2e0f39f4f41ca48946401df7c87f9b2e7d66d3a4b4ca78bae9caae124a841151e8aa082e7e765964e083e283c9fc418648884e01e041243f887fb23fae75df211fc10fd31f910fb10fb7f0871276a1cf97358f2730af1c3471c1e72e702938f303568e7023bbf5b18f231fc78f0eb0a7210fc1c01c31c21c3e74e7223b90c41a29254075fc5fecff439ce86fcbcc1127cde7799a018a068bf3f7cd033de5782060d040c401e9c0bb913e8ef8427aa1ef480b9117dcf722f97f9fe67e2c5d4c2d6c444c61b589812b91c89b931040e4ccece24e16840464448e44e224a5eee093fa20aa4da9eefc0f9620788be914d244623e0c98be9abe449d727e325d70d5c7791bfcfa5ebdbef1799fc68b9a8616a047f7378dc36860f44d3ac9e86d86c4c6469083129812807963cf7e889733e09f92e65c822788ae0448fd1c1664544325b38280510234497c890619a20128073fdf7e8937571e5f0ae92d72937923a25733267892b99c41a23414927890df3dc8c6dad9884515d34040f4240f49f9917dbfd0a1edf18aab2e44c5746d5c4af0a278413791fb670f48238a34ff10ddb7093e9fd04802fb7eecfc9d8313f363e5e19237668646178421870f3004001f5e3769cd93fae69c886d7c184ffadfe3f9f0e4e4ff13c0e9313fa9e3c5bf1a7d182628f4cff19ad733f85849d1e99a3264d28c621b378a60496ff7a784f21e3949e98d31fa6b4d288513e50431048948701e10ecdff0faa7e44527e2603b2665920e4563fd1d74ff04abc067b96cc723df4e17af9241ac0101c0502f8e22ab4f0a8744225753f84fafacfdfa7e4cfe647363948b917e8b757e3a433fc19bc93cb84ae8df89ebe9e91980c3e980c1e0b0be5722e33f14fb1fc27e3cfdfa7e4cfe647363948b917e8b757e3a433fc19bc93cb84ae8df1624f5f4f48cc06134c060f0585f2b91759f3f85f0aec9c2f81f8e7efc7e33f69c49c91486e88e9b8a3d1e1939e2909f722f9e407c36810e146f0719a2115c077a389faff79f6fc33f6c9c91487d553e2abc3e3c50f2e8c7b39160c1a40870a2f972210dfffdfe574e9ffe5fd048d71de5bd77922239f15624bc2b02a27442115b81cfe7447a9f03e67c8f91502a3f1e22c32f00812fc5fbbafc170d85cfcbc3123948f42a527912305e0841028040012f67a67f5e488886c7b9ffd7ff3f8f8949d3ffafe375cef5bc5f7a44467cab225e2b054a72110ad930e7e748f173e0f879f47d150547c7916d87dffd7ffd73429fa304af1bfd1ffe020f14bd3bfe3d8e1ffe3bfd0c08ba37f9a592764a584b19f932c95318371ffd77a18937f87f8f7fa7fa528529f2910d492212040717d7fdcfcb2e3fc98b2f64498a666ec9835643dc9ba620874a9fd39a7164c810f2448c5391257f7c3e9fd00810bc5eee7cc000f187e5804d7710e682c1a004c5cb27a68d7848866b7b95f87f1ba33f0cbf931f691d124bc9fc5eb9f8aae0b9371c5922e8ddf5f7d39a3064e040f8503dcfb914577d4be010e5be3b626a35646af828e080da5f27801841a4f0b96f4f8e19fbcfc351f2c09eb12317c9d146a8c5cf0e001832e2c5a8fcf65c1a20468923b40719a2113407c06642454f885691404641059678fa00aa07782bc142c12258fd4c1144c4d0e6ef0721a900b80742f627e5f47d9ff11aa3e63669ca22922ff0ef6bf8d44af8fa1a5e48f3909e497c6ccf047e7c60b806098469a0687a168be5b91895f8bf829912e46f914e5aa1bcb504590de4c2d41f6aaa3ec50445c7698df3b10a706f969fc53da150d8b51a0d3696c1aaed10a29a221a4079f2f9b1e56764f94c89540c6c1e9a792b104e84da7fa67d34f252763c9311c58fd710d57dee280c449ded491af79368f336ed4c270876f0a368330c0320d6d137bdb8d53cd95254c0d0320d7d110701a2016807524f)) (wd2 0x331e5bfe4b83ff05eba628e717cc58458bb9b0f6c665db458dd845937a11130ab973e83de7e3e4de42e3fe27e2365162de3a68c207c6c24c2bfde214834483c00ea5e5025b3297dfafcf07fd6cbe2c2c6ceccae798d91959981122978705070276e66de4e9676880268488ee44e41c8688c5601e143fdbfdfbfe3cffe034378478f92cfe2d131cfa3fc2c4d3f3a9cc90c380b6dc69437d47b68fc4cf0e073391d1dc45b22f40ee27b1d99d5994f5ff2abc3cfdf00ccff4f83e25992e4d1992b67c6b0948d3f48cd1e4561b48d4248a7bef93e19a24091a4492fda2303fea27750f77bea5f37bcab9b63e5e98a81795e9d094674f8b06d421b06c15082a3c61c672f4f467832299f3ac00589287fa460461c6146378d4fb84a251cf9f6efdbe2ef9fa7f1da4f2767cc9d72747412be5bf4fd5bf1644491dd0d71ce15c1473a076924f3e4c0988b0be8e81d1ba2744ac158fd072127354c3d00ef42259d45f78fd53f85d10c7ed6fc11fa18f003a647c16f898f20de0545d1b5722e05381174726add4815356e1060aa723b6a1ba23f642e885db14e086d5e7c7f904f56d40da8db5136a3ba24f0e59aa627c078d3f8a4f9fdbbf92ffaefe7e9ff3bc1b4c9fd7799cfa75f280320441e5bfd325d6ff0a824e47eb183171d10605f26411e867d3c13c4bc1806758759f59759208208fc8042d06a988a01e0fefdf4367d808db58e96ae97c8547c140990c05f9011911120013c377bc9a3df8c86fc34b15f23f50030824561641846c402801e0cfefe29fe9fece04a27e6729cc9f270d8847a8ee91e4cf211fa673a9204d808a8a895f843bce4381671304cd324d1d155508c6afa7efc67f3fd9acf9991cd3da2c7a3bc5a1b52124dfca7945086165d45a2fcf990c2689021a4928e8695c8394d108b6038307fd7fc9ff0a733ace239a606b87c8872f8fe47814f224788f71087b03c8f2508a747840723b9aec439d0f43c8f6504f28046379dbf77e5bf9fed4e5b5fc2f06c8f16c773c13747dc5b0dd46235771c037353ffbccf36d0d018cd235a2e22e3726c420c68886201c48cf7e67c27c53e0bf7b8f22f999e59223de62898dc0ed84a3922e8b67e62a0e664f8537253cd28c9f28601866118ced80c027b95227))) (wd2 0xf2653abfa7c173d0f860d79b58db933f0455b96a7afb562098812f08032457f88788bad998ffbbfc7724f67f1e0271ea373230983fc5f42faecb173090a04f6abedf2371e065e3e2778c0c6c4c8ea44f210434422f00ea217edad719f344ccb3af2568dd97a00d725d2fb9745284d90a555affaf8a79e564fc99ca94aaf97913e1fbf92f5f51f9b93c7a7ece8855d3277a6e7c749ee7dda3c799f39df1ae7ca79e7239dd9ae17577913a17cf8b37e0cff2e3fb653caa7f103f103933e6cd89d4e2a50f1c6150f8a8764e84de8e332fa7e79314658b2eaf9f899be59b040fc07e9c78b29f0660198c6621997ccf12160f520b))) qhq) (wd2 0x6e31663c1e57c17bfd5f9e1d53aa07e7b1e449a428a7c933d6a74725c68f4890a884fe21e22ea56bc104e2723c99cdf1557ac51bc3c620d109b3a8023df690086610613151cd062a604a9d8651168c5188c2808d3e220e534422b00e243be9de4efe13c207ca5f9f8f2640f04e71e6d3af5c4790a39f30ea638ff19473b3a2e63f58462e5f5a9fbe4ee4869164a5ee3c9ce84e8a39d9d2d693927c791fa3f7c9e35fc1c047b37e36811c0c76c53d64021f7012d44f9aa86f2c0004cc03a01a3abf22be24f6950a889f352f0a1805b10a29a241a007529f84f80fb1f867ed85ed27a6e116a0aaf140419920bae44f49f227840269a5087482e6b126225c6f3f27f63f0d53e5b0bda4fe845a82abc501066482e47ed3e93e44f02eda5087482e6b126210334402780f5e3fd2fdbd4fe5ec57510da7cd422b4305c54bf16a9c7ac7f47f2f1193c6e2f4500cd45d1931c4e42845f094bb23f43f28b2273e7e2645d7e4605d9eea205da446a5f42820ab2b3be5e26862e227860066468e25622ac4e17)))))) (d 121 qBY (d 4 (wd2 0x40cc81473fe2fe9e9f13b9a7c6609a70b24f198d2098a616381117b1c287567fb984614fa110fe9047abc34b7cef37f03ceb328b69f3309955b6f3d3e667d027d209008bad3ad06364120a4e9f7e66b384421111cda0862bd4ffcebdfafce9c9f67ce196d8679f398b03e8200b7ce104da7efefe69e08108e5c262153ee6041a8b399942fa7a17df8b7e94ff1a9c94fd8a7c0bfc059c5f2ae02d60933cb3e6f9886c0b3e127c2c1821055fde60da0706e091105e62bf229f9e16766a78b12094147203882618734484500eb67213f7e1fe2fe9de4bf65f90bd587a28c8b3ed45302fc31c109012c7e651047e541fc8bf3c2f677c2422512623e0b34bcfbf3db7fa78869781663a0a30a7edf0315c586616119c0d6142b37c5bfb7a6e47a7b0588b0c6a09c1fcfbbd88789ee7705c0b19c84d808214dc8beb405c831cd36351b8c9f0dcb7194687c842100c215849410d8aa03cfbf7ac7fdd18985f2b33af4056cf0bf62171a1042254511244dca0a07a7f10be51f911f567d48a50a88f40a18514d108c003c64404e1c4d81747c6194bfae7f7e3fce7725f85f16164616b259e5f3662302f84f042404b1f32503b6a7fed6966778484448e470a610434402e80edc27efdf574de4ef935eef0bc1733d44189cb3c5fda42f418e2619826592e672cf2cbf1bd6f32ccefc99262997c9b9172877b4fdbf3eaf636abe6cdd8d67a3db0238e042a0aa5e4d417852b4b23f2bf3ecac2d0914951d1c5989a97b9045fb4fcb7b2ff74fca9adf84782991781b829ade1fe9c29d0dc0508f4e3781f674e3fdf1fc79979a9a0a21da38a7253e0619fd44646c9730267473fb3afe9d8e53e93e84e04e9fe94f4f913b1d827c8b883022f7cf7c18ec1867f5f13962c791217cc702066a705801f3f3bddfc5f3b1ca7d27d4c26576f4cf4f999f409f4824022f7cf7c18e904875fbf3363c22117cc70509ddc8e671371f0a47841154231f507f518f8122a82f8b3e483f94368b3c90d90511a4e2b0fb97c6b0faa66b4ccb2b83a511e66218879ac3718580873a41fefc17602a22cc5188a1b410c83cd7d0e781ab34444700ecc8e35ff3d0fe2ffdadeafff6bff30dac37cc3610d89fe3dfaa5f722de43608b74a3f16388de53ef04310dea86f3a7039dd2ffe3b5fd7fe8f0d88d630da10c837afb9de0628d1111403c52a7f8b9fa87e093d567f12fc973f2cbd12f859f165e433c10f87435e56ff27c207899c25afc0cb13c40dfd72f8cdb0f9e4b9fc743fef9ff365e832d1bfaffcf40d59a2021c07ff09ff11fa7f07f5ff0ff247e57d1fc97ccfc2cd23c11fff6f03f124247e17c5e827d6fc67c0fc91fdf7f471f35f45f49f5f3f419df727e4e4780e9cf2f94e318ae4791663830aaddb9665b9660fa84475395e8fca723be8e72e206019468121ff415e6f29fe56faa7fd5fe1bfd56f929f86fe8a7d03f96cbabcf94fe29f853f4a1e14fc94524df014e4170173d53f26be1ebd56fa287250f95fe386fb29f814f0b9efbd7c0c01a222240718fc3e53cfc9fa3e2b9ca6f53c9d9a756e1d7679b7b8c3ba1df0a8538275e0e7ae8cebe4fef9302624c173c5489d7f391f118e674fdfbecf87e5af95d1f25ccf520c15b3fb5a42f431c4c3304cb78c0daafe47a38e0192e9321de0a15a834aed7816a5f9f9f7c7d1f9323e8ef97fcb98c9e2f485dafd11795d661a2d0c85d5babb539020fbf998bf88f93684f2431565722f9f9bd79bf11f529a53c8a66375718638fe8f0538ba46fe15707313a554e2d465c8ae469e2df247839be4737c2f229a3991d2871a64f27dfbdabfab417d2ccea30e27d5f06371c190481d5b8f0068f9017cfc55fae37a5a113abe3412e477241) (d 117 qpz (d 142 (wd2 0x2aa30ca4ac62ff2e4af6db1fbc9c45d917e22e1171368c5c01a0aef64b36aefa0918b92188626f2599be824016669032193e2e917392abd2052111bb075b429d9027f291f012be792fbc9e4cb45e29d036a821668fbab491b1ff2e0cc50660b8e6d979faf3f270fd0bc11d0f50400dfdbfce37a62dbf0de79be88328d112cb92128c6f89738f879050652edf9e9bc23061dc17a0c24a2a645301c7c3f07d1d93cb702748881a5c0a352847ec9851a0009865e7fd88143b404443ebfe6e6769696cf678a4c2747a88275f393880ed1fbec6af9c02fbdd9c46d37e5e7a1ea161c049bf220f88391c52010093bf11cd02319a80a1343c1e00e7671442011f89fdfd5d1f82383b08efc970d1247ba104fcc2688ee2e0488c228de24797abc44613025e30586c363609e22c5df081dd3fcfd7e3f4fc981da66b2189476632b91064f28ec76040190189e0bebe921adc843111ee7667db3d9e7f6f4bf6612a05692bcca84a927a1a0f497e5492841c9cc9e9e3d23a204e64e22e22e7cbd7e5403c5cc171d793a0c56fc18246263fa7f2c7e18bf930f13c5744ea1785756248aed58d3a0c2211f4faf30a8cfd42899a7224daf95e2e1e5b85986fbe821860e1b62082361e1180f12b314aafc2f0ad1304c2f24df8bceb0f0a660897b3e9e123889120c897a3e0f0b021863480c234402480ff9f8f7ebf6e7c9b1f6b899709e76132c9c9e0b9c41c3d0797783ebc96186af17220d9f44ef7de7ea9f9e68be7e133f98245667cd520f2bb1093ca795909f1d60be53dffd16130184d08243219193d4c41ca68885f01c7e6fe5cdbc0cccc9c08d37a787b3b123838402a2808880978ffdac0d0848c8c99504339efb3e5fd3ece5cf43e1a326045ceb846e5c8a1ce9dcfd2e4bc020c186a5c43cb1dcb59aa418e77c10abcb5c92b89335aadf40430c6452092bffd39faf8f85729f07c6c4e4bc098d965eb21f38641e03d3c4d73b2144ee3e7eaf010c31940711a9e1400793829430391403454e100c20ad6e33) (d 13 (d 140 qe7 (wd2 0x81d8dc6302783289f33fabb1e7f3996cf8cec9f89c27114670050ab5f9c93208ca74f2ac926130a008204df3a4e74abd3278456f1de91e72288ece2893e0243b797c7f22629e867e689f689d08dfbb00b030991848d058394b3b3899a02313195923567a02592eb6675bdbedf3e671787c8e5b431b7a2d82d978cd040df5f2396d5896247333054793c1a651e1e8f4b96c96c98e14bef47a0bddfbd8fcdf7fb7f019ca8ff8f9028f91c8157a53af8e8b8fe91842905795787819209bf339e4b84287a51e25c454edcb9bc8f830a5d3dbe8b4792d057930124fee3f48945622f8611ee3400804c297180c968c438504cebca14a1de1180ca1940b80451c510f0f701900a1e084a1542024024d904a19918a3028ca2424827280051e9d9d3ea73f9f1fb7d8ca4f521247005abf248c8c1348a72b418274a9f91904e13c243993b22373ef6090efad8fecfa5f8ac8e9fced09f5d95d39457af9224911e5f0392b1442b046ca72310948b4fa609896049c38bf5a625288c1cbfefbe21584d47e67fabaa8fbe21684c70c132a881218fce961a0bfa448874db973788f9b84ef4590e6f97625a1e45a56958603f10e7ef88a8c3562b8b8249569f0ccb4613e5889bbbb38527d748fe93e5fe63490189d27aa4852501a89cabf4925232899f8605394a7282003e40d02a94fd246923dc5790102d26a646401d6d0c7b468245fcde7d8fe3fea48e7fe0bf1298ff42fd1dc126e853af9e27a66b48ae14813724dc400b9409f7c1f23ff0f4a4082df1ebf272b9dd1f323fb1f84c51cff9782a7f95e47304995b97c711c7e40102d8c40d8132499041b29f3c0f18cae4110698c20d0b03370e5e4f79f79f23ebe7f9ff26b937d2e8cb37a77cb96134d911f24121f79bcde2f462bfb1c0e467d692491de87ba2cefebaae3f11f6dfa6d9f29c4b43c8b416f270b87fd8fdb12cf70598b15c5211c8b4f86018fd653960276eeb1775a271dffa13e653a523235e6ebc0815e951a2bb5c7141e2962055abba921fedf7b78f7e7f39b627eac8d1cb05e7cc8c4cc497a5e95886c4d4ecc1ab67601decf45983edefcbae757ce193d15fc94c4f0362794421929fc71d043a8192deb67b6d1b9be9f77e8eff6a72dafe17836478b6bf1ff70dd37019a2e771f814ef73fde679b68321d4e9b113b5fd2cc15edebd7ac6da6a2f5ed45495043d018d7d529083e2d3b1a9604103c29753537570a1911b573b37ed3fb7e6d0ec07237c762d9cc2f93761888330fc0436dc4ae26106d8184db40bb6343a110f6da09fa7ad9edb4f6afabfc279978b94fc5c4817291b91fc1e4f00993c7c24605e7e9b4b8dc828797938446d1f4c7eebfafe7e1238484471f023d1f668e9a210d84ae0483b89f45d8bf58fa0bc95e84af88d9fe57b388ecce4c7f9bb3f5f97ff785c16740ec30bfb0b8c2e9cb3fdf85d30b26a4c9157893024c3e4392cfe967f809995e4c45a503f7e17244c72f06e9e724c893370e5921d1fc078d0496ca4553f900fb3807e94ff264948d17f913c3f4786021e45fed1e378ac9c6257ee260e62b453c5ca790de48b95cc12dc44c1057ed2bf61e20f6b89e8bc22f044c14f0accdfaf307344cf122f243964a8c9801c93f077fbecfe774713f8ed2793b41672a9ecb6531f863fae2444a8e33a063e71818f827f25b21886d217b8f27f1eb893026049e5da2c13a674ce810381178c502ce68988701dfd1e3bf6f67e97f9352469fe4c77cda1e4ff0efa3804c8e22f21a5e2ebc8f29cac56dfa056c3234c8c881fe93e789e57862b7fac4113889a91b737ca2f06b6f2fecff4f14627d3749ce9d1e5813e9b00a9c48577588442e9932ced80b384ad2a6ec86dbf7af24129d269ab1ca0817c423465e41880b4502882802d61882b60c64e46315e51af8fa49f27d3749ce9d464f8c0edd88444e9310083d33d9ecb093273af35120938875388846e2a63e33bccfa57ed6df93ae9067e419980e9c1999ac882522d9549d7d7c83115b47f3ae2f8013ae0b654ad950c10092c4256c833c6b397d06495b423610f4c601166c1048a021cc353e4700f86f935890519040cc5ced46f935890519040cc5dec1fd67f0eb49f122d04f048c6013d1c06dc87764948021524e8ba068c5b71729e713dc9f44aba8e8424a08705901eeb96a82a16b93430ac06a928084404cc2c40f61e5f)) (wd2 0xdc631e7808204cc1fd7e34e1caf8e0d28de244870be020f134102342a1f870e40e85324051229c0fc07670febf1a70e47cb06946f1224385f010789a0811a150fc38720742992028914e07e03b8af6f8f47f63f46369e56573577125000b14f0440a5e4b44809c8da1cc0cad0900ac69a5047f5c76af8a6be8c9c1bc5a88f311030310132f0957e27e7be7808990118b85ac186086c4301dcf15b40105a3eae100c207f9e11)))))))))) h (by decide +kernel)
private def whd:=tree85 d (rL8 [zte,qe9,zTI,qyG,qe7,qtl,qL2,qLD,zZi,qsl,qq3,qtr,qdN,qhq,zTv,qAZ,zYL,qoR,qjf,qx4,qsY,qxa,zWo,qeJ,qAC] zte).get (rL8 [(uLY),(s 4 9 26),(uV5),((fun t=>jU (t%268435456) (t >>> 28))),(uDe),(uAg),(uLC),(uMh),(uDw),(uPN),(uK9),(uBY),(uC2),(uVU),(uLf),(uDU),(uOl),(uQo),(uVr),(uJu),(uQM),(uVA),(uDq),(uHY),(uNh),(uaR),(uZ8),(uGk),(uN5),(uBd),(uLb),(uBR),(uXZ),(uIL),(uEp),(uCO),(uWq),(uVx),(uOQ),(uGd),(uJx),(uW9),(uBG),(uRV),(uBw),(uG6),(uBE),(uTj),(uHo),(uLN),(uBn),(uaU),(uQt),(uKh),(uNX),(uN1),(s 4 12 29),(uZo),(ua1),(uJ2),(uFf),(uGg),(uOU),(uVw),(uWR),(s 6 12 8),(uIK),(uFp),(uC6),(uIN),(uLn),(uOE),(uTV),(uJv),(uCu),(uK),(uFt),(uTM),(uOi),(ubB),(uGZ),(uFr),(uDi),(uA1),(uZn),(uCp),(uAi),(uAb),(uJS),(uPO),(uD9),(uBy),(uYD),(uZJ),(uAW),(uCj),(uLH),(uRf),(uah),(uI8),(uHL),(uDD),(uMR),(uOC),(uLS),(uPC),(uIz),(uG2),(uRM),(uIj),(s 5 11 21),(uC7),(uOS),(uE8)] (uLY)).get (uLY) 8 5 7
private theorem uCoN {c:Context} (h:known c (follow (follow VH5.get 79 true) 23 false)) : False :=
 Gap74.udq (d 66 (whd 0x6d3ca041a8c2919475cc9f3f1f583fdc63968be02e61eab208b7a0c934a0c90409972d1d16ca3790833910943f441f3060be7fc64720728e12212ae2603309e659475cc38ffadfc4cf4e049e417e6445833044a91d795e4192faf3438fc9a2056e1d88e648881b85594fdcfd2f14625d178505112a053ba246202f14c69897ae35ef468f5e0c3452c1f03e4fbfa91c57c51d17c2c6e5b071ca98884e08f1c63c62526a63f75f75f2502ade2007f1266471f134f3ebf4fa661e9ea4248c822d3a7a94433335d1353178b62d9fcbd24258d3cd0c440df5d9d633f54d9d5328bb3bcba0e936a706669e4f9748e19c673eca75ccce665339d9cf5f74d535384eb3a1c560be30dc655fa3befdff57654daf142a10a4c85a75eaa2366d08b565ecc1b22ee6d49a8f5f3da204ad483109100a00faa059e0f0a4091a004a42212028220a0526424aa04cc2d83be52420151043909d48f8261f1d4fa3ceaf12a498f104296dc0b698f304947376033062bf6adb915fb55f816d8f1433d1eb8a2b3055bb66820330579e7f6dcfcc795040a08bc509980330670e59a202241f30dfcfc7f4f57af2b65f0b33b5d2e8beee0b1b8a8be0b252dc62c55f9fafe4f0f33d44502abcb9138172cf07852048d0025211028280a088281499092a81330b60ef94908054410ec0f9f7ef5780cad45f2b33a942e9e2fc28dc74772d2dc6ca1002fc45f9eb3590402a3b8105003eae818140072234485022d) (d 21 (d 109 zte (d 121 qe9 (d 16 (whd 0x893384fdfb33e978fd8c5cfc8969cdba48d46a3dd152f2d9681ea5e7286423132b0c3f1bd556df7e2c5cbc8d97a306eed6d9c58c8a55b96eafe77324709250e1a0cee26eff7e7e7f0dcf9795b3ba907f3e3eaaf044bc969373c4975fcbfb7afab981858a9ce44b871285f4fcfcfaf932f49e7f99a264f60e6fd0e592088844bb9ae6aebe1f5e3e32624e0988c3114571a09) (d 129 zTI (d 4 (whd 0x1a8c329afebb5f7ed7f399f38c059b5f1ac359eb1d64a41e3cf6e3ac9a89b13066899abc72e7ce742631d5f5a6b336f0d233266bf9c4652fdb879fd49e28e27e9e033388c15f3e670b0c8525af0305dba80d7e74742248a564e20e404342403eaa7dfbf5db3b3e363d9ef55850853c9e30372befbfd040911b40c4b71f7efd76cecf8d8f481e71d5615254f27840d49abefbfd144947c130dcaf220c651e7fece9cfa78181a99df9fe26422e9600405e57cdf028aafe7e669e02010378d84988853b899de7edfce7725747f5e1ea674e11b9e7f3e4e23f627385847f51b31baadebfe36277989858c7f27307362913e5f3f5f3f3f8be51d0fa17c5ea871a7a5c22530bc52a49eb8cf18608c6e5d8325f542854a5593ca383f62992fe7fe7edf9a328ff063a8e420419feac0e8a0242a4124110668206f9eff7fa8282428f80662491f186527fae9fbf4ff392e0708d13f1384e738ce4182773c319c931054922553b2949b5081155e749cce784a1246004af688ba43b70abe1fe1fa7f573b3ecfe3d09c9fa1039b74272123f26e340fe01bdfcffd1c08dca0014474844481fd50b683c29c246801204284432089a22409c040840ec1c98100a88444210d8773ddf5114cf05087266c4b4161839008b7ba9f8604122940b81f2fc7eafd7be6daf8b65ed4c5f3cd78b17522555e549f2b7fbf938b2f0f05023525476e1bb0621a1f1401f221f) (whd 0x1d4ce0d21f7f27da2f8fad1afad61ac48bb38e9a81af9e2c7593527e014458b827ca6bc8b52632d10fdfd629c75a3847c52c46313126045c8d29faa847f1efc8e38061e8fe8e2393e81847f0504ac7a3f2e04c748d0e37256d5054120f46971cc737d0d0351caa5645957dec619453eaedf9f9bedd23f62880a6a78a4291380d0a55134f0869250853dc9e89935c1c089a8dbb52949906850151e713a22f2ae1a6610fbf27cf45f1eb26bc29f178d6299fe3cfbd041afbe9a529fa165f27c5cd7a2cb9332d2f257df5e3e994e75937c4df296461b2649822e8dca7b71ab891f7f1f6af6bf4f123c2fa23af9a3d4411fdca4f0112c22545479782d163f01bfacc8f22942239732c88e45551dcbb1b8d5047671449c8e86603087dfddf8a7c93fa4fc9f37fe7f87f143ed33ab20a7efff31e26fe4c2984fc94fa6a047df5643ea7a3ff17624fe4c4985319f8b5223e46c4fd0fbfbbf14f937f49f93e6ffcff0fe28bda6756414fdffe6bc4c3c985309b929f554399d5643eb7a3ff17624fe4c4985319b8d5223e46b4fd44f88fcfca3f37297b7c2741ca729c6715fa6c13efe23f1c6f15c9725d53e5704c2f34d50f9d239d1745c97474c8f10831a211841f121dc7f3d207ea7a2719606d09a0d04a24c919a7218f84e2617a5713f17bd260240c2e449a9dca762e3cf8c251389e44af04af0248c2e449092f971c861cd518fa0f9c79fe3c7f11ed4bf613d483497dc56f0f71e701db3ea39f7c7a87bc6b8e7ddbbb8d61fdd2d287f51f71dbf75cc849c94e0c40ffe7e7f2c5feba9f972217e461e3f6d3f37326606466de7c4c0fc6913cfb9b918181a19191cfd5889c9bbe150a28bfb15a7e2b4f22b4fdc4b7e24a31109cab4f281ed0aef19c2cc936f8a8fba396bdaa3eea07b1569d0a9b7040f113846f25892d6f9e4b1799c5e676f077c4ad33928d09c20068cc9c2227097e28f11171a212901f5a3fab37f16e7c0fdc78b4f2b44f25eca623a8568eac53d591129b392f2c319ebba39826ab450235256f1512f66315104ae7f3fc9feae89fc9cc139ce7063d4a447abd0ab7f027ba2b92e06584ec11e08d16950c4f84fefa67ca3a0e9ba4e99be4af446be406949d6cf685419fd008fbf5fce2e624fc3e173cbcc191bad0918bc42670ec00c0b3f2c7c7e1d06b617830718a9a1241f5a2df937e49f9b7f2e4cc00cf12696c8caa58990a92e40242348417d60195011938a739e47c8e4c0d8147259ae2c23e6f2fcab87d2b7ebdb0a7f49893687a1f414f82288d56a5c1f147a11245d1f9e84d9a8c19b26de0c334462a03ea6cfe1a42d7d9167ec38f85f9077f9bd12a977cace4bf117c642cfb0d3306efa125f46ef8b3b11530592599e4843a6ec909f04f8fe773dea2cc0b26b3259afe48439268888707cc4fddf1be9ded3e2724fa93975272751167b1a98458b11126bd446704d1ce34d9ed93644111fc93d90e038ce2399d66020c68886707e0fcafea0fb4ce26792f053f20d29c05c60d1b7941ef987f05d1fc4a0c880904db7941e61a8830c524cf3e5e0abd41a208101a092091e0d06f45d6ca21231cfc5fc9fe85fc5cbf45d1f25daf220e23147f4df9f8d70c323f259b53378f637120f9f1c19163e049a2860a182c0b147e4b22cbe8ec8da879bbcfb778f48b3ad24fcda7e48da24fb7513879bbc72a2019f4473fd81844d62d8e73e8062b79fa734e7e921ff23f1cf0fac8c883cf9fbcd2e2aebe8b4792cce851b8fdab8229f67939b8bbc3c09e95e7ff2f8c17a964570578f791bc8a07fb467ff39fe334355305fd21a6525f1161289a83148e46804adfce80e4da4f4ac8e33b1e94a0b32e6b3eb8a87ba88882017990a1740d3bc482efdf7efb7c3fa92e99f8bb6bea14a5d746ea44d02ed2ebd52b5cda7622469d08976aabd7a251cebfbf7f3c5f387fcef4be99fe2fb6bf85e2fdf2cb7685e9a847aa5d7ea3cb0bf3ed19a7f088be9aa47aa951da2fa2d99e12b9693e743adb1a408ab52e2d8b199a460084dfb97273a78758f8e422ad4b96ca267230080c74ae2123323efc3efbe90773267847c3c66232e73cf825539e78d26413673ae0fdc99e92a9975e7c9f7cf1f380c1e734381c381c273ae2717f6424c48987107dc95f3fafeb78dc9066b46c16e6b23cd5e9504c9ac7e3aa642be94158aa7b72af2990c56c59f74eb254150540a1ac552548ec5483210635483703e0c5fbf7edf87f91d2f4cfe2f6d7eb0a697e76889a82f6d282357d53597374ee2517d62c58525edab36a4d1d154d7bf7efdbf0ff23a5e99fc5edafd614d2fced113505eda51657d53597374ee2517d62c58525edab36a4d1d150d706159fd6d9be9b0c2a72acda60bbb81f804c82a14573c007309727501264106a20a8828cd500920faf3fbd8edf4d92e1e8bcba1c2eee1f813222d2e207801ec979970499118b222c8284d4f88e0fbcff9f6fc24cdbfc33a4dd0874fe5d83971423c4ab96103d881026f9dfef9a2040498a1470988986793efea4715f14745f0b1b96c1c72a622138a3bf18f18949a98fdd7dd7c940ab78801fa122f473434c389c9d2c558f03a7867aae2121098e5f)))))) (d 16 (whd 0x6d3ca051c094799c3dbbe9ad3cfa2461d5f4133ab047b7b8e6564cae1435edc710b9ba3dffd50a2d39cf4b2748b0a72b9309b9b23d87271e17a8b612f44b181a45d4140713f21898d39e6e5f7ebf889ad2dcff9cd8fe88bbf51e5d10c8300425e0ac5cb909d7dd8fe35c4084098861898cffb7af97be743eb27e0561d10e18351e4a916b53eef96920f19e38ec7c072cbc567373e665f96e2774c713e48491904ad393d4a21999a3b8424181790b2b2ee1bf97a4849de7070209e10c5063c7ecf7e5fb9949ea4248e80c57e4919d84140454e5394f115fafc888ca224821217e404561db8e28f0b9bd1efff2a0a2c9cd3c964f485853caf02371b11ec1c4e1e5a89b0da25c603245c3a79a8142389c7fc53f667fff77f1c50da72e9ff4e7b2797116577fdd027d9d1532c360152bd1d6bbae713dbefecc9fc86d3b098a96ce07231817ff99cff97b3ca684fa4cc754c3627f6d38c45381c27062b38d8c4993e5f33a649a1c8638c48909caeb3814d77782a9987a9f7c597e553cc84ab5a40316d77464904058d0502d49ce0b1ea1c4646464b434112d0e242de3de741fc24217d2a4f29632a2060ccb7c84150c4c8240b2cc4ca47083f27cf49a488e08e089f041217e202aa8f065a052149231044c25a0d984233448c01f59c4850223) (d 103 (d 6 (whd 0x20a04da793e034ea7713f7fe6cb5a1d2bcbfae3de5ee44fd688f44a0212d4edb3a10295fa7fcee90e9c49a120dcc1c7a489f27b89b84fbef3ff47ba6fa63cf4b1e72e9119ce2ba6137364307271e2f11b2ebf4091ff5e30346fa6727e5e5e3da2ac8ef0042d948aa2f9fdf6e6fd37369e56cbc88b36bd5c51c85449795a2c1cc4510e676823f4144b090b231121cf8e3307ecefcb76c8bcf6448fa14ebe520dbb4e9d4e484eadfaf922653e44895243c8fdc93ecf3fe1fa7b6f0ee5d62c68761b62c644e04e04e66238ec2ea2e58818e9de9f8e3ac0ad5cc10724fafa29b1b38708723e70f9c2b54c6214834443a83f7fcf7ffb98f09fd2cf3dd09faee6bd90dcf21b3b99d0ee4748e97723be5499eeaed0bf9c69e9c2017743a8749d89d4eec30c6f049bf17ca6f86b667e8ac66d33ca6d0ed0ec17ce4df13784de46486d11174c937944211439ced52e6606653688877d31b516f042e4688bc9f7fc59b3fa5db27eac7b933f2417f628d58a2f4a5f42a099fde60d5b38304cc0932704689e385fe7bfffa7e9df3da13ebb35d90dee48929d81c2701c4491de52b1881b6932390bfbe98265da1c8711cc98121d81262f43eb6550be7f7cfdfaae4bc3e8be5e43962d7abc6a100a4bcb506c2b71a1c380e8ba8408289226e0304d5109e0fc1bb3e4eff184564fd59e5da4f2766ad13f0c43bbb89230ae24bb8e3194ac515fbe4c0993b67622c504ae300939a1c1701faa9fbef9f47e9d6534bfe5cc64f2f481f3fa22f265868b41a57a1868db4d3271a4c1f7f662feac9b44da4d1b10e263e122fc2fe69b8b0daa4a7734631170295ca7631e2ba88e2af0f4d2b4b89da0e445281e03edc80d80e5181450c022e20220d0620f8e388491e776f67265f569f8a6f44c9f744fa27807753ecc848ba566a7c80829a3ba7770a69e9095d1f4fb0501b279317162078acd9f3bfbf51c2305e1f45f2744c35774522e4d8813c2e9796249ac547e19179127882a7c6a0c235402883f7ece5ff827fae9ff8ee8dbf4ee33e25e18e98e02e3fe9e1b6426502334134427f5de229398e24e24e32bf37ece36f4ee902934534c40f18e6c6218834443d83eaa047b3a7c3f51f9ed17d5a1393f66acff3a959109011791792d160a6e06262bfdecad09088989c185a09effcfcf94fd75f3349f53498a7b5969f9d2a41381ca649e5644c3a8f3fde6534221c8ed319a090fbc16e31f8a7e93caee3e549ca57aef23b32753b0d254fb3677347040f07c47ca73a4b7bd3bc67cce76268e149d7787781f27d4fc8c6f7c4848e87b4fcef11e7d2cfed17d59bad81f933f41d6ae067e5e49ebaf93fce434e2c97c2f87235f5f0beddc89cf3b8877c7424b2ba0e57912e5145c9132c11438231bd9c220ce51bd0d28c5b17c833fbd7c5344fef5f440334445577c9f829898cbcfd1f44d95a2fe96311382d281c110f7a02ea4010e74ae3c4eac1e7ece2fa5a10843be3b8e9ac45875c9e97c87a6b3fc635c9790b30ea2c1e728cfdf320f91a0b279cd7f25aaf13ecf705d86324608cd1affb0de76c424e68786007c71fdf8fd5f57a66d2fab65eac1ac3ab47443a4bca928e28a8df77b14e3d084823a2324d44e44b73ea1d411808429505505208c0830c214303564618490e0026330754418c610c04830304f0de01e002798018145771e8cd12da557e274fc7ec6d7d8c23dbb348323d2e7efb8543f133eef49ec6022786cdfb8a25026e06847fff7d195c5f07df4e6f37a531e8e5d144d6e7133a61a69cd022b3be680bcd6da78bf944c47f78d81b47df9f28948ca5e32b4666de48a47f1fbf9be9e9178529b95271ac4053984612b8c2331bf06229c94e4994d8fd1f5f340d2f93f10368d80aa17891b881485551341a295844603788048200816753edf030e4a7a6fe9b1a4ff0076ffd40dd05d91f737276e5dbb504d499f5d731be8c3a340d7fdd1410a31a1a1601f0253) (d 13 (d 110 (d 129 zTI (d 118 zZi (d 112 (uCu 0x21083cc3560ca5352a) (d 121 (uK 0x47c893634daa) (d 82 (whd 0x3a9c48fbf8fb57b5fa7891e17d11d7d0ee7a0d1d079071072527a5cd028f48f17062a3c0c46feb323c20941a0d088f84722ecdee84ef3f9df1a7a23f0ad97960f44ecc407bc4894d0ef728b8a2c28b4814464a5a1eb56da58e12cb6c06d391d3f1e56e0f53fe07156de1aa673e5f4ffa0d5fc841ecff1fc3fa087d3600370ecc60f5d87c7e2bfdfe7ef171b8dc9b6115f7b207) (d 140 qe7 (d 9 (whd 0x43e1d4f0721d96cca113faeb7f8bf22df847897d3e26417344f889844c8b618b5296a5fa3c4c9124471598b7c03485f22f813dc90341c41066716b7b44d22672b40d2f97d0e242310c49a242181f8e3d8fe677ff0983479649f3c849a7f13ccfa04136e8b3c3bb1fd91da1640db936e2501d2443ffe3f4ff9385943d949444c45fa7e3ccc7b79f215a97ea7984c780257e420c530590e4523a5e31a0ef60509a9c0e41f53ef1f7868489add4f5a547013f1490222673000edfe30a86346225dc829cfc381eeee27ec13a52277dd29115f0f8aaa713d9f4fc823fa01bf37eedbe4c6e48d8dcf9bc825176c7684a21bc25923c3d811246f67a1e9b840a3cae22360ff8fe1fa3e263e4d8fb0f1799245e1f19581363fcd1c0ba2e40d01be17d794c343e271320e3253e2703e7a7e103ecfe7e27d869f67f0741747e4b0218626c14dfe8020109d1c005dee30ed51f944ab1f9022fa5cfc9833d12141f041f1039a5e5f204ea1ea42e21e5de3ce7c38679f1ffa18fcc09f5808bb5a138b243327e8b858185019109899399c49c0d5f48242de25b3c4214b2a11d83f2a72a82b23d28442ccaae0911e085d05c84470c62797204aa41870e205cf2a210335442c03e960e03e443e933846d523e737c51088532e6e4734c9982aa6d9df1640236b6655cca4f084689a077b0b946d1fe174e6e333c84793cd492214fe17557bc0ef73b8a38cc67fcf37f27ccc53d03c903d81f240e081db1aa48e3b42070762c6430240e567c202988688a07942d13e1d4aecff7c81c998903c40773119f41c6cf33f67cffc4ffb22d611e2a7481d1530423981c8b3033c31f5491ef9d7e725688e0d18fe08154d4243e503e50161dc2c683fcfd7d5d381d081774d45dc2a0710c51a212141f5b2a850ece7370bfd455829633f93699e5369de276653449bd9d9ab8c88214791e4429449bc90d8cf0783bb4b9981994da7e4473c82c468b7e0acceddc6bd35064b3c2b945a5022b24065c10d6f88d6105a82d0294038bef81f0c111c67be49c8e28001204fbe56bc0bd6b8c7e2f9279facfa5313b477f4762b224e076b0ccbeabe4b80ee84e01cb2a04ae5dc618261009293ccfb3f791da073bca8cc11d88cf67b889ff88fe9fecb5e3fe8bf47f92fccfe1675d7b65caf859715f917ce4e02f555757f1c28f7cd55c0a57fe36b4f1f826897e82f3f1480a5555e2fc42d268887b07c74fe47f61f64697c42ff874d28cfa3a630bc4e982cf23a65245aabad5713a643a4de5807430e82413d3a7172a2e54c827ce63e7a78e97572d6e8e9a0e910e861d0c3a2104f874c439668909607eed989389e0768e479d02cf564c7f0df93ffa378a4e5dfa2ce8ef92ce432b2561fb91be5f0ec8c632fc0ef41bc6d101bc3071b3c66e5b8ee4c7f11895a216881de5f1bc7ec0b23cd8ea8d06d0be7f1192f6763fa579ba7cae3f4fa49c5692ec5682e9b8fca7342f941927db9c0e2bd05f99199cce64f47916ebf47f49fcfdafe3ffd7b12722ff91e97e51e573035ee3de47ef08f13a52347b12df0f605764d4c90cac54f978268a7f825f5521520465f7b1fab791d2b78aa828f19e9ee2f65fa7398d2f28cc438ba73cc4988cc488898c91420e2147a479439a4d1f935f2c0b14088d2b188e238911f2310831a241ac1f5b2a969f1f94e6fd20cffe8b4792dba25124b518f91fe111093d8487371249a91d3e3018c5c6d182c361b04ee0ef99e45babe09f8577f4f7e4f013c7f49b22f83f42f6277821c0ac1876b8a42383917c934935ec9fbe0f00f45b8086189b0408d110ba0fbd93f6fcf9f9fcb4f2b376359e6822644e5c084000c9c979351282c7f7cc0c6c2cac2c0900811e48c44f4bd502fc709e6f8567e9f9b4f2b2bb58bc9a2f06364084ba122bca92959a5cc0cad08efa9622354e9f8271873e7e3f46f369e566e1686039968f60e22a8ae1e22f23922b4e7e3fbe6065688eee9622693e3ba7f22e18997a1db26dd1722262d4704ab4f48808632050164792668697e8c4589af2f8500a33c0edc169ffe22d53ea0511d9948aff169f4f277e93cfa3af4d84a6ac728afc13022bcf0f7e00110bf7f9f07d2788af84c8c2711410bded01f3d7085eff8f26cf188af4c21c8629e49889111e227b47fab5f21c8244a4883f05c04288c684c4407d2efcfcefc27e979fb5f88d23fa462d44ba8b0acfe6823a8e52a049cc71ac0c8d32e2f37d9c8f9c610d072fa304625459110f23197e413020a0400c78713a094ae27e3fae28bf868df4636266654466e2376e267e06002182210342e005493f3ece37488220606022588e2104344a2d83e76691250290b1260822020586ca36182008e200928f11c40a42aa8740d068a674020c824207a87713e2385f67bfe5f574fd5fe5da4f27665c1daa1baf936eaf9250ee9dc072c0ebb8a1a30a396bebe4c0993b41cef03995c3269df012734403483f4fcfc79df5677e9f83b84f43b65f12ba86cef4db4ef46d077a0eb7b47724a0a98f903bb7fbe1301343b80e7e3b03bb7b32b0814ef012034443883e3be9bff2f3f7d29ec728d2f48c7972e742e73f92614c22e5cbaf4a1ab9a11053f7d78b02ca7e47265d7e1184af2978979e314fe4fbef3e8fc4dab26bfcb312737a36b2eb4e17267022f7573a1a1e22f07bf662fcb45050277723b820c2982acee5f) (whd 0xa06644a39fd13defe5f30ccb3e3304d2b31314c5324c29e042cc49e2b23353fdcc230a7a11730cc1324c20e545382983eaa37f7f9f53e70d4fb22cfccb2d321721e469cf0457fc7117077d310d7378247dffcfbeaf4e83a779f792c1683375ec5f9e595d160b259b3c044ef578addaf55c7de6ff5e58fed17e17e04bef4e2ee5f12712d9ecaa7d3e2e3f9fc8fa3c93457c547ea9a20b3448143a94e7a8b65ea3019d308f94c35024351acd5f6b047af9470a1f718c23f85dc9f8f2f2fee993e4c9f26c4d04a6e22e2f4e5a4bd4bc74698a4a563cfd76be809dc291c470751d3c74f1d59f4741c648985f07c5c3ddecfdb8fdc4ca3e51d1b881158da4e17424a04d25eb1105210f18292a599894c150c0d6c4c63e7dbe5cbd3d151c94cd0054a50672d5840a4813c047c13952415fd7c4045414b434017fc85044188688c5307c47bf2fed7f3df44c4723c8b32c2b22c490d93d74044d51cc21bcab1d84920cfef5f0c032dd0a108c2308731cc2f48c45fc7d33f3cf8f3e7e569745c3e163c3933e091abb1179355aa560f9f5f14861cc04c41824a704707ca7e7f5c52fe1aef9333332a233757133f030010c11081a173a45f3e3bf3fcd90440c0c044b12041c8688c5507c47bffabed3cde4cede233198ca668dece2b3388cfc0600d96c25e6664e77678bd3c67323383380880c0601da38c05cc5d6d12712a153f79fbcfbf2e964cf8b3e382ab937cdbf2282bd1970712551e082223f0c0e5a19e9e224d141804a785207ded3f6fcf8fcfe5a7959bb1aa393834b2512f2e04472f26a54ed8fd7cc0c6c2cac2c095e228bff3f27ebfe5e7ff210cad1e4b3387d749347982c4287012c4ae3a1a91cffebe30196d04bf91c84522228bae59f8ff5ce8cfc3a3be8e391399c06352799c47367158813c2070c89c2635171cd2af3f671dd34820100884c26113965222125344e3483e23df8febe9e6f26741f59e78231940f7887de20b40b6678065845cc6486d91e07c87f3e42744f04f0086183a3e0102344a3103e35f7c4fc1bdf2eea0f4c7c7fe0fe78573f061c10652186f9f97d201fce00de6437947da428bf3c07a67fd2bf987f907c1dc0ee041e0f086fb36142244c3d03e23)))))))) qtl) (whd 0xda79409b89f7e7ab9de4d725fabc8b31d4b08867c6cba16e08120082a4a0f30dda40212c6f17d9cb235e1084110d4a7622c3be08753c1ec5fed3fdff0da0df5b3bb07d9fb6d96c44f830d028a1bc8611b4d83445391be45fe7d88a71b4325084590c3b682cecf1c8f3885edf1e8fec7e8c6d3cacae6aee24a362ae09448bc9589013b1a4398195a10fe86904650471fd94ede2f8f6d7f67f1685f37f1605f9e35be5f569625704aa42f2aaa103631fb7f7e2f1656847e4248ac2893e66f17b3e8b2fc29c57c11a4272063fa32226111d8a62244fd3d7e122895e1e6bf15c420fcfbbdefccae0b3c9fced09f5d994e3b54367928493a872e247792cc621d998e6c4a7efa609976871fd83626238976230c3ecc1bf3cd57e60e0edbf8b43f8cf95819dad74be674b11a895a57359b424331af9cfdfb83c96823f00811a8b115b571fe73fa7e4fdfdfc687e27cb3e0d447bb16a147d7142cc7c511733e4fccfcfe1c9a03fa3507e310719a211541fc36548e272470bfcf7fff4fd40e7b427d766bb21bbb5ec930253b0394923bca5609f06db244e42fefa609976871f9c2721224fb4c05d21e0fcedddfa57c4fc13f895c9df53c9d9d36b7b9d94f27658c3ba8e58a567cddb04fe3111c8a7d4f4726695e0e3f1c23922896704cc69d3d3effd8fc1fa573e265e566ec93ac8dd58d88a92a1a4329e4ad939243f3e9e60e5e847e4248867434c514bc9f7de7d1f8af5e4697f96624e6c496d65d69c2e5c45ee84344f343cc84a0f7ecc5f9e4c47c4444ee4733c857059d1c79ff668dd5e8d388b2dbab2e1c7b939025d1d55aa09380244fbb348d31768da103c43cfc4850225))) (whd 0x40810dc6ab675369e4aa37c7d8d81d136fb4695401be207a3dbcfea6446e7a92860c3d92f4e9e44091cd3910b8f8e449d8127f269e7efe5cccc4e7e98993acaf9a489cca784234f564489a48fbfaf99194f2642f999a4a99133873b3a07f9efd760c3a9724e4f44c133d80317cfc9a85c4b986123260ac990c19b67f7c99224e25f68d018668885407df11eb7b7dbe7d5e05f472da18dbd16c16cdc666016dbf8fcb6ac4b1d8e0c0d1e4f06993d89a4d2e5b25b263832fbd2647117aaf8a8fc959febe77cfc9f49e4b32ce8b20b28e2c0e05f2ca16122c0481665495999815ea549fc7d7cb20760222561df0593f852120353c3503e3fb3bf96eecc4e7e98993acaf9a489cca7841b994f564489a48fbfaf9919989910d2262306e87f8667ebf4e9e4ed27a90940340c35f9246634fc338650e58fd7e4444dd484adc40dfe0d19b65483f2eb93c968f5094c7078144f87901d0ae494ce47667d7e67c08c6608600a1353e2103ef8511fc9a3fbd4e9f23d3f43c0f43c595199099f07836f98e9afcc263e76c07d3b0271c553fe0c71ffd78f1e7c9b02c07b04c17bc6049c9110da0fb689fcbc6c1fc1fc91d37d6c36533981bc3425ba60932f898b488472248cc8c9e6116febfb33fc2090c8442fa4058afe6afe99ffba2e98e92f17f5c5d5c798e0be2c41ad8cf3492e0ceac993e09bb6c1a8a27b4daff7dd13e18f343460e07e07e13ec84949118d60fb69e4dc0d0feffd59ae9ae97f0bf2c2d0cdc2b38bead14dcdd0c088868bc1ec7e14dd01478ff7ac79ae9889e9691950d68b13b95551fab8b3a1f586a7d9167cff253208e3c8d08668229ff1c7241010ea06ecbada3881984a80944a04500a38a1516508533c9502a00a028a816504209552881d6ef07f3fe577d5135f2854227608599323ea890ecd9b4a3efd7a87aaba855603adbe8cd1237))))) h (by decide +kernel)
private def wna:=tree85 d (rL8 [zte,qIV,zTI,qsY,zYL,qoR,qe9,qjf,qEw,zWo,qcW,zTv,zZi,qe7,qSJ,qyb,qto,qtr,qdN,qtc,qdT,qmT,qAC,qhq,qFp,qfA,qAZ] zte).get (rL8 [(uDw),(uC1),(s 6 12 6),(uBn),(uJd),(uCH),((fun t=>jU (t%268435456) (t >>> 28))),(uTq),(uAW),(uEn),(uAK),(uWn),(uF6),(uIs),(uBY),(uBM),(uNn),(uNj),(uBw),(uB1),(uQ2),(uBs),(uJ2),(uLA),(uJs),(uG5),(uH7),(uHH),(uAM),(uOE),(uFp),(ua1),(uE8),(uWM),(uGk),(uCM),(uEQ),(uVf),(uMn),(uG3),(uSH),(uQM),(uLE),(uIR),(uS7),(uVi),(uCK),(uBG),(uMT),(uMU),(uZd),(uZ8),(uEl),(uGu),(s 4 9 27),(uKM),(s 4 12 27),(uTt),(uFf),(uAh),(uFd),(uLC),(uC2),(s 5 11 17),(uaJ),(uWm),(uZ4),(uQL),(uOi),(uHj),(uN7),(uTk),(uN1),(uUU),(uLz),(uDD),(uRM),(uDJ),(uUB),(uW4),(uHA),(uBR),(uBE),(uX2),(ua7),(uDC),(uSe),(uOl),(uXa),(uPr),(s 4 10 24),(uNI),(uLn),(uA2),(uEN),(uEI),(uDU),(uPB),(uFw),(uEm),(uIa),(uG2),(uRI),(uEF),(uS6),(uEZ),(uMo),(uAg),(uC6),(uFm),(uGS),(uB3),(uFS),(uFU),(uEk),(uY4),(uBr),(uNv),(uCE),(uJv),(uBj),(uGz),(uOe),(uGB),(uHo),(uDp),(uHY),(uMN),(uIt),(uRB),(uDX),(uLH),(uVW),(uCZ),(uB4),(uMk),(uUs),(uBB),(uFo),(uFe),(uA9),(uIc),(uTy),(uLM),(uDP),(uYX),(uY6),(s 5 11 15),(uXA),(uN4),(uDV),(uVw),(uQJ),(uVV),(uOa),(uHl),(uV2),(uMr),(uIh),(uKJ)] (uDw)).get (uDw) 8 5 8
private theorem uCoO {c:Context} (h:known c (follow (follow VH5.get 79 true) 23 true)) : False :=
 Gap74.udq (d 109 zte (d 84 (d 6 (d 102 (wna 0x24084813f208f28e4796c200d1fe3e6f5fd3bc0687f2f2394728b23ac1a27238ec80002a96474683021de0f223a78080d54508981fc7f1e6f5fa7753f2e4731f4f23f858995897a0002b2f1f31533bb839393c081ad144430eefe1ed5fa7b94fc5d061f27a3c16131584bc80002b1787c6a527381c4e904d91422086f1f9cdd7d362e7d646cf13646c32533c6eae79260b93b61a69f44e10d83395553297edcdf2f1f87d992ec61f7837c9c36260843c7abe3d0f271b6cce2722a9c8d14afaafa1930ccdf3f382c3649b9e889984610be0813fdbd3f827e7f8fd9c8b92669fc13f1dd4283bf699dbbf1b48fb42f0a72da47c6499ca670610c1a92b93f73c2784f12473f8c4c13111b02b89fea2f04e795f9b427473c077c27941817199ed35c61651640d822456567b44f681841b51df32602608a1e2af9820ba13c88d4010084e8e002c23bc8102f3fbbf1ea0189f8f33d7209b81a241d95e7ede72b34d2ed7995e6268746c803c69a534d2047134001e0bceef38bce8d85cf200ea0026e040121cb25363d0370d0efeec97d444c97b3fa4290a5dfbdcad1c939a4734622ed4d29c6cadc8e54ba0e5e83c8a1f71dd11f664491132b68e5588c20fd44effa7893927b12b1b2377c5d94112c3759c6c95d825113f9b0c6c30ee828e7607624c6bfdc8127452e290371517fdfc9d3d9ed57cda7981cc32b530742f48aa45e4e592abbd8595a23baa1087c0bc403fee7df9fcfa9f3b0f63665ae19f849243c8d23c8abbe196880692ca1121d8277eee7cfcfb3ea7cec3d8d996b863f09248791a479234f865a201a4f50890ec0fa2705e060ee10c39502205c4c09e51c8f0fc737afa76a7cb2790e772251875a5c78d12349dd83269fa84486803caaa9fbb9f3f3eced4f96dcf9f064760c49326b4b8f123149dd83269fa9043800e446890a33) (wna 0x423c8242055290d0ce8735ebf7cdc93d4a793a5110e717484045e051c154785fdbdfe9b3cb06f1f7f4be17d3f153a92fc2f4911d739047b378ac2d4f2fa5f68e4e04cc9830fd3a2fe45421e547f673fa74725ed7cd85af9d2cb6b1b0b4717f0446b4e694fadec6c51e180199197fc4450ee444c0954a4551c8f7f6eff4cfc31e1efef8f27894e27d3905651c2238362522a153fcf9672645ea545d488841ca914224342a81081b83fbffab9de4d725fb17cac164368562d05f2b1582c6e37278084a1d583cc72fe20b31fefaccd7824e9757c7722c8ff5b3aa382ff9e3fbe4fe31cf6aef9ec3b19d5d13be1dfbb13bc166931ec6074701ca779ed1324d17fbfd8963da79c4988889826a300f7553f53d7f647f4718ea8fcc708e31cd57946247daaf047f47123e359231468680d291f28c7e8cee1c638c718e4f3448c4413d188ca15c8a5fcff95b57cc87af542a113b0424af544872592da01f7ebd43fd3c0009800ec77b72383f3397f2ee89de4c764f94c1327c9b13427ca629826338ce48b810490c5643326d75bf2fa62189df044c59d0748e2e0e75b7fce7f7e9faee13b931b27948249a84190c9a13ca4660e198cd4818590990d732fefa4cef3f0ce07238a437ce7ce7dbf4aebc4281936d93e5304c9944c67589a13e5314c1319c675102c59d4ceb6265befa6681cfb1a20891c5a1aefdffabeb9552f2a0a42a41c9e5e54886c6c840848396c6d894fefa9aa121d8e220b576b0240bf12206e0febaf93725efc4c0d7ce161a78989818b8b8b8915ac398d7e60efe62626f0c00ecad7cbc8922fdd43fb2fd636abe6c2c6ccbd1816c36b130725442552f282aaa9e8e6562e368a006a4abf62238cf4a860512100a9b87639fd9efe5ddccd67ccc264f5993698cc269314f041201153cac9994c7efebf3118cd08842234c26a270c75b2a8dfdfebd8ba9f970753f263e67e3d9c7c2d2d00017c744c8c4445fdc5c653c0818c0d44517e44cefee7f4c626e3e35f1b0588c85e0a07fbb12a1efe2fa25e42102bfdd8cef0000510094470deff7f5fe749c95eddf3d876a8fba2676dd8f61daae2a146b539a249de8f3f3feff62d8a4f23038e328d8f03ccff22d8b75510dfe7ece633d34f9984d0009f6eb69f13431998cc26381c2903aaeb2ebc798cc50e9fd438922bc551c3f4ec7ebfa7ec6734f94c1327c862689f298a6098ce33927c0824862b1732167fcbe98862b38226287148539139fdfb3973ccf960d4fb6b1a1f2c5831e3c78a22f5b96b8ec589f8c0197870f44f8dc40a42aa89a0d14ac303018440241004025c499792a87b394cce4053b6b3830404108ed2d2129c212e3842911f028e479eddf4d6e1ef5091836bd40dacc8f6edcea694af1e42a10e54889325d)) (d 66 (wna 0x7940995f9f8fb3a193785e28522a828d3f8d242d08c0bde54668cf3edccbcfe9a1cff4e22093f6e13dcea2989dc4d697014632941259b99642d844b4149464ab41884f3dce779fd09408884ddbccc7ee7e978a312e6bc6828895029dd12310178a634c4bd3fba347af0d497b899cfdcfd2f14625c979505112a053ba246202f14c69897a7f7468f5e1a92f9e7fc7e7cd0424f926b9536b021bb8108c0fd050cc3255b63ebe4091f28121c20110893ad4068fd0a448cd1360408f893211) (d 121 qe9 (d 118 zZi (d 140 qe7 (d 117 (uSH 0x2d1e343a53cd4b0925e4ec0525872aa7c81) (d 4 (wna 0x204caefd5e7f3f4fda2475cc9f71df1d876240261d8049bba79ea7b2747844bf1eab773a9875083c4feed3b35e67cf52568e048118cbfc8034cc5b373e3f795cbe4d64beee2502905043074fb894842b431eb941cc1c152edf2f94cd73f71295c4492ef1c1fe7bf7d3e4e65679909195414f3e46491b1e924e502524511fdf911196741449194110b78df3b9bf6364f89ccaa799091907441279f23248df244e5025245123efc9cb3a0a248ca08e59dc9dffbb1fbf9f6735324c6cefcbb9a7882a3fecfb343b19542d3c59e9ff4c1383b4c8114427fbeee0ee46bf9c504510b3ced04f18ce57c402a662da39f33afd3b194f69e52091f907bd3d3ca4883348bc9ebbcf784a4dbe5f488458e7d3cf42662415733c7af17188a734e2240490b4083de5388920824ed39771ee02509b57b126c67e9c4e8133070229a1401bb92ffbcfbff6753276d7cd9bb65cf478a25f12c10901135ac5396150a5a91fdfb0b253848444cd653420b14c67b33efdfe75e51b1e0f816153e848e33d794812f30cb256b89e36355cfb4515f34cb6565284ac18468845006effbf9ffb3e8c9f89b3908419f6822e8a024248d41306a18bb98196a0a090b23381862214f15330fefc7f9d4e51ecbe6c2c8db3b2d0be6c6c2c45f1be0854148beb2e70b4be2d4ff7ecd4f0905e046ac150bf820868845e06ebfee9f7fecea728f65f366ed9d96847761622f8e7042a0a46b59738ba6b10a3fbf6164a78482f023501086bc10434422f837167f6bee06e4be781b59c1c74f37031744700445a50e5f6e8137f9f9bc201370422014d61205f851221) (d 110 (d 129 zTI (d 13 (d 21 (wna 0x40ca18febb1f7ec7da368a38c01ab1f18c318911c600c31997194d008e31a616c83a03230a66c92937c0a0a977c698cfda180286608c2fce11b4e7b324c8144767b3e96d1a77603e00c1d200880821600183321082b21162b200e50c9a40ce18e1242045603a620c80c98c90cd8e08a271dd10a27ee7e7ebf8f1ffc068ff3f25ab44e67f163134de732531e02dbf1a4be2ff4ff8fc4cf5fe22d9134bb84897f8963f7bf1e4bf3e4bf669702740324bf52e1e5ef90ae83caa1157d42bc8372e8570a6496470a35727f72ae3665502694f9e9709756b138508507c294292ac2ac7c5e43124a948f06e5f7eafcf93a79b7819d927222c5e3e46be0aae82e360e162c2e56ffec606880868486e7ee20c43444288378063f18fe7d8c04d3bc27c18d40c71cad50ec8e760768765fb50c70b060410400c4ef59f33b3cb6b89c6fe109161f18801009300666088568c222b00943340b85624247e306033190ec821e9b77f4121d107e42a0c124ff49fe47fc7f4b4f03a2627f53c3c5bf67918320851edfab517bf05849c8cccd19a6146310c809fc098125bfaf4f09e43c7289998330f33466944288f9410c412a62101bc589587cfa7ecfbe9722e9eca3133b1093bb44244bc9c3b09c904e3e46d3d6f4f26408f57944e839094e8a00de29e273e9fb3f4e45d3d946267621277688489793876139209c7c87aa4f5bd3c9902255e513a0e4253a28037fc5e2b8f84c5e9fa645f9226d500b13646c22ced8a199f29d391c1730e0d788120c49012b08a110282c2c87088e10086422684e69cf3261f87e0fd31fe6473f31f48ef83d158b57c3ed84d5183f2b702e2d5569e3f391cc6305f4c00f10dc20448845a06f04743e9fd7f9db1f0d9392290fa6a7c55787c78a1e5d1ab9fac1834810e145f2e44031e6c7935b0f86197eb7e6c9060becd689a5f782fb3c6c7085e7c09ea9852e30a5948b7470878a5d2bda5754c52ffafbd35e7283d5a708421f09426e18724403e0370937ff5fff8c27f8c2578dfe8fff021682297a77fc7b1c3ffc77fa30022f8ffc852e93b2052e4b1d626592a660dc7ff7bd1893ff1fe3ffd7faa514a7d4886a09109000dfcbfabe7fa74e66fc193724e8965e4def568dc55685cd871658bab7feac99934083d120f73ee44c33e33f4a6ef99f627cfbf267f3e608a19f39b0f7280da7f989609abe8ef1ac2264da1021262377a61986623dc11b8f03c6f13c8f0114d21463446390372fed79edd7fda2e5d43d264c9043f88189905182f4c2cfe45ebc1045844c003c20bd9114cb9f7677cf6dec3f4efe645d13e79df7b036d308123d37de36e74828d01fb1522721378e8123309cdfcfd80c88708ea680407a09046ea12285189118ea0dc7fee1fd97c87eed1e444c3f2e8259f2300a609684ba25831041ac1919b0852c8986061fdc04a50d0c8d7e0424868885e06e3fee7df9fae45a9f2db9e468ec1895044a851e3869f97760c9a100648b54e21f18f3fee7df9fae45a9f2db9e465558320808af1c245f97760c9a100648aff10ecc3857a37) (d 101 (d 59 (wna 0x662da383fb3bf96eecc5e7d98993acaf9a489cca7841b994f564489a48fbfaf9919989910d226231ef551fdb6133d4fcf0e24cfcb11f67e3b71e1c80f27b11f22e1841f93bf1e3d5ec9888079c8bf3fe56cdf321ebd50a844ec1092bd511d8992c96d00fbf5ea1feae0410743be40f68e31f925ecf43e93f77c661058f9c66a98e0bbb116244c4d6e21a3b89c127042c0586ecd391575fc618c498724f90d2b0b408c477c63f7499d652e4fd35acf187842c7dc61f546ce0bb6258a2646434ee4e0a704581607bb0f4e957afc631926392790d562d046307ebfef3f6fcfaba39b55f366e16a6bdd4551c094bc1792f26a1408dab1fdfb0b2b42772f2a562259d70a0f) (d 132 (wna 0x240e87a2da38cc2ff9c7f993eb98ef65ddf7b1d9ecfa1b7f69d445bd963c38ba68ef760e8c47e26d7fbfb259ec99ced32e9315957bd8252fbfb37fd7fc5ede72e9fb38f3c9a64db8ef53469874a49b3fd85cf60db4db1d102bfc8e9e71291c4efc51aa5cbaa322faa75ff677ff2f8ff266174ee3fdf1777fbdf4590bf13779545cc2f74647a31c146826673e61767e0c2e2a2d4cd90d07c2b2ffaeff4fdf58f1df4333d8310f86a3190c492a221c1b97bf32fb3cbfedeff7cea368b1e2099af7caf64b8812e0bda17a1f3bb97a5560af62aef05eafe259498807f8b4bebebd9b1e85ebbfe280488e0a7d54cc7a9f9f847d2cceaad79d4351d4dcb2d09aedcb3fd49a2f8ae891ae630d40c5647c3823a8ea3aa7d11d4b511594b84a09cde7e7e41fe31ff51704e39134f2c485304f03a8e3a045211d3f2440848c8480d275276878f4394480e335442c0378be5fafb3f15ff4f54e7f3d51784e13cf39f704e272d13fbe893bb1d09e11467818f25ec54494ee9ce282729e8744e99d33a33ca28d441b4e7a7cbb3bbbf975e25effd53c178f273472e2b68fc3bd742f12fca1e123e09e4ac12c39ee5ee4fd1454d4d47ca44960390d128c60dc8b307f9f9fe13ebccdd57e6e171e81d0be1605f5fb92c88aae922f938955bd9febf73ba7d225128c404e51f7eef3e7ef4baf456abe564503a5c0a173b949c736b95cdc773297cbeb35a7eec202877b3310dfee5ff025c103fc59e7f8fcc278b1ff38fc31f8a1b045ec707e0756c7e21d41ad12751daa9eb2c4e0f92cfe14a2014347650dfefe3f2cbe1cbdfc25884b35284094439668848d06eb610469490a4fdcfcfd7f0f1fbe01a6e08f0f916a68f277188d37f23483c169bc6493e3baa3d9a2f8e6af78ad113c53aa8244bf243f7bc792f3e4bd9ca0940125eca1e5ee42a8646cc55c42aad229158ab0722ac1b28d9010f813e512a16afea1521c828b23327f9bcfe5cdf0633930fdf25f9282f09b8a3410fe37c28e25c930ddb4111bd0cc1bc0fe44f23e9ca06c29d2486904103b3d204d09192261ac1b84a384ff9ff04f5f7ffc26df3e07689fe67ccfd8de5af7a6356311d14f48b01842f702625ee0d1c9bc8093953fff5f9f09f2397830af8e16642621247623b277227e541d07af530012ef05ca684e96d8ac20889010d920c326261903799f77297dddf9297cc38fd7a217326781782949168f90290e1d2ae248b848b0ed17c142459a47c3961c1f2d8730695c5e6992dd82f53f8761c137d55ff713f75f97b3ad42f9599d461c4f08f0a37520fc3eb71e005027a2fafac16235c2d08810400c0c1414933affb4fd79fc4c3e4cf2e495cbde2f0b8f3c9f61117bb150e674e19bcbc5c50010054bf3f78f2d4e177e492518b097c4bfb2ff1267263eea30b2a620e825f096572096025f4962961ee8fd83b30383121af2ab3783af321212f9f897cfd4d12c448c48c492bd86e4aea4782d944fa660c33dc4fec6af97c7e377808fd1d16efc8ddec543c5d59f858681af610a9a68c49e5d5931ac0e0fa639b0cf5706bc0dde23925c75e38be88de93d54fe8244200bf17f3e2e343f03e05cfcbc624eefa07e508c0f8251a6008021fd1f61ecfe229a6b680e2353c260370942a0c9fe93fc8ff8fe969e0744c4fea7878b7ecf2307110a3ccf41e2e1e47c9395d180e346310e200c0f3513024b7f5e9e13c878e53f510a283886228218825483e03789518a4d7e2f15c4c262f499f16cd171ea27878713c8f11cef399a53a740f1730e123bd4ff2e3fd5de9e4fe27e3db437c27f1a2e6a185a811fdcde370d912e0c1e2269d64f436c362632348a28fc7c7e1f46c9c8bf243ea241ab825604c8fb24314d0412b5ef27288286c4ca243e46ff4f4fd7d9d53ca59a641cd3191f08912d7f1c9e5c3d3d14105ae1a22f3ff0ffe47feb8f3ffe09c82091f81bf1fcff9fa10a039ba3ac731a9e249208dc8a403da1200c6723fa37ee380b13e055b048893126259210c10b39a241e41b84b7ffd7fff8e7fa304ebc6ffd1fff80987dc852fc2c973d9a10f787ffef6643188be9cc90a5e14b9a5e12d911dd9c61b71fff5dfa18e4cc913243cc90f32414b852e94b9329643d648889206fe5fd5f3fd3a7337e0c9b92744e2f05e1a3568d98074e2ce050e3d5dfab2664c080f01e05c9aa720e424482a837093ffdbfe79ff18feffc3499fefc7fc9a09b2dcc7e7957c7b091f5a0ef820e1b2ab299829a91ff5fc7c13f197f906106f8828c489c7ecfee9ed4f966d8cae1d999464139702e4c820ccb1f27e3b066d02ff424c43e31ef6146bc5f8d5b050b2701053809bba769a13626c10d1ffccc155f440d50fdfa27d4e2f2821f8b9fd0a8c137389c58b43d1fa5785485d98fc7df1329cf96e93e3ef2582d0626296fcfc41e5a14ee67b96fd99c2c66ab1ffcbcb1f22deb96b322820fbfc9ee7223bfc391dc2518c820ccbd8c20d9960cc8f0814181408213d6502097d5f28b01121038ff38fa8ca727e1f19e781f02c61dae480d9e1637cf12456891f7e7e0b49e021862f8308d0f8960ddc0a60085802304642073e0b10238213cc08650cb31b01842f3fe305f4d1f1d434791c4769e5a40da62d878fa1fc7f030707096c199f70a59) (wna 0x16ca4662327ee7f1189735e3414448834ee8918dcd31a61405ce99fdd67e88b887287e40aa8ab9fdd9ce00378382e590b5ad5c87696804c477d3bb3c510c167bd825dfebd58ec7f2e5fe93fb3ef0b226efef787cf89a5149d89c3afc5e2e5e57cbb959eb8584f5c49d5274260fa1130849febfbc7792f43f51ea8b09327a23cac7529f6f9e45d3eaaf34da214689836ae928fcb9a05c2328c50a573e57a7d2a8f2f295111493afeff649fdefcbecfd8c67785e0b99e1da22098f7144542bc1cb4922650d349d2088a27f9fde658167e73bd29488b6afc28e4f9fbedb11e2d1f0c8a918e71e9c9903ec4a32d8210d9ddfdf224a8872adc4729f7f5298a3897a2f858dc88e160a7953111d34e34e252ea23f75f8bc1c88c544206e0f))) (uAh 0x107d5d5f9f95f68d948c1641e208411220542080533404ad7e09202106849e4acf100a038c2b57682904e3abc290b1))) (wna 0x7832bbfd79fefd3f88e9f7c7bb3bf1dc3b9270ee015101dfee4ec91993f9e80c9a90ec389bb13484ff774ee7f59cd09a6765044625cef663fb7fc93faeec7bb3bf1dce788544073f5b352be29fe7a0326a4774ee0b04b3b4fefddfebe1f59c86921bbb99d01716fad9991c3fe72fecfe9c5d479a93e661317089ed2227c13e24662278e924d3fdd213d90fa2441fefcc46336720913a9310929a211801bbff39ff67f29f871751e6a4f9984c5c1b013da444f827c48cc44f1d24abf484f643e89117fbf339b390489d4988494d108c20de405ff79f7fe16bf6abe6cdd144be5a3d85a58b7e2345e78150bc90599fdfb0b2b67e1e4232a8251d70b439004cc823330031888900c06486e1989260922328c883b0e360c2351801e2d7b20f))) qhq)))))))) (d 121 qe9 (d 144 qIV (d 103 (d 16 (wna 0x62d9f675328eae454710e5c8a44624815a39ee9659b9bd041dc9e7e13280c54e7ac16480127581ca68745006e2fe75b94fa2fa5a3ac77f2e84737258dd1af8d6b7e74b4d61865f573f29ac0a2b79f3099300c86bc2834f6638a0027e793b21e9ec89130276a05f4ea65212243642ebe1d8be891479526494a723b12213478147045fb3b1fbfcfa22f927f49e0b3e7bc2cd02d291e117c8d13975de2a03224e5ee45691cd239da1da53e38098598a3ba7c89df6846767eaa82429f4e9c4b287ffaae2798309fd4f386cb3c4bf5329629c48b112da4b3959cb31d4d3f987ebc319e56d3c8a7ed4d422cb37420a8fcfcfdfcfc1b92f43e98727c4ce82e47d31e38c080eb0e6255c7ddd87137813a1c4265e7e7e7efe7e0dc97a1f4c393e1e741723e98f1c60bac38610eae3eeec389bc09d0e2132fb9f5df9e229f6811182b4f184d207c817adad5e7608a29c430c593e18b80080a7ce00318f911303efe8fd3772695f293ebb8293a60a4c4077949e7732a48108bcf204a68406810f295fc7f8d9fd847ce127bc095c812fa9c813a993292188243e3a037812aa3887e93fcd8fbf3d9cf1e0c2f087d9eacb3a74cdd352ca72455b1e456d459d2ceb33a8daf6f0c4f56d3914fb49ea22db17853e843f687ffdf09e60c13fa9e70ce5916784bf5329629c48b112da459c4b02ce598ea64fe50fd78633cada7914fda9a845e61e84151fbf33f7e673725ebc8c1dbca263a58f918b8b180803ac38f08957f3b98389bc0474388ac1c7efccfdf99cdc97af23076f2878e963e462e2c604eb0e09c43abf9dcc1c4de023a1c440ee2ef35de67449eb2026c40ad3e19110e216b1856af9dc08514f10e1aaff21f927fc7b0fdf4ffe79e60c178087ccf32c3a453b0b3b4538a6d4ca58a7122c44b69059c859cb31d4cbdbe184f2b69e453f6a6a10c39a1f1c01bad8fdd9f3e7d9b173eb23279658e37d52491b2aae79a48d361a64e49e899143b5ef1cf9cce99fa6754f291d1d16491116cb1c61269d0494fe8490bd7791122d) (wna 0x81069b84fbe4fd677a75a61c4fd32e0271fa627a7d227d3383d37d2f1fb30bf00c24ff73476cfd5d5e3ba274375b3a9e008663f7efe353d46d57cd859fa897c2fc8e88d302b2a97921242c4590fefd898da7a930830888688962fcffee9f7e5f0f5f7a9fcbcc6871fa4da651383417e3f0283cca2f079bd7de0f27a7c0be2e6293c44e85eaa7bf78a79cd1ead109dc2d2198a72710ac9fde54f144d40409a1c0d01bbefbe69cf726fda349ee707b67d8f8dc5cf4f11a569fef5a796437847872e7c7eff1495b231c3a08b93879910c149c2d15ec3f348216842f84e967cff9591d3ba5f8bf587b8991cb11f86a4938790bc7d95a232ea8be8fd9da3ba724a48bc4883e086e5d513304ff59e672e9fb389c9824cab4d3f8ef672c7d394c993f3956945d264abfbf9cce696650295aa44d82e27f76599f2cd59e117270f04a7ece5659934be42c7a5f38531337d3966b2080c87903f3f9fce2756ab909122bc0f662d8f9f7fafe565d7d5859f29b93ba58f47a28adee607a3c20c423febd64656cc8087c2421a44880ff77ea31caf8e0cf84f4c48cf2c434f12c514428dfbc7b5e17bff1dffbcff7e9feb98f3dd5df9ee69c42a2039dc8e7bee5dc9b803606a80c9f9266da7008a4feff70ee5f53c19080087e9c53869119dfbad9d4f055331447ccbd173d423e1c4cf8f729c0d969f4afa52aba2614bef823e8fdfa1cd3c8cccec045d2ca4dc9488dee160e3424de3e5731323278888097e843f7cf126e1d7c3dbe02796543d20a9641ccb09079087c6042239eee822abd40cd7f96de9e6fd9d39f2f230353111becc2c94fc9480df7cdf3030de773031d63c087cf7d2f2167e162257189406272f65128fa05164f74c87aeeb92a6e8b733fadca1fc939e4f0797fe44c7ae0c23eee8f3f478797e2a8f3123a048f08f88eb42042de2ca23998c8fe663bc422514f964b018321134bbc1214fa1fbf439a791999d808ba5b3928897e49c2c1c5449bc7cae626464f11101694a1101e7deba3f67c32f94e443b5002d0a1126821d85124fe7721c4abca066f1d3fae7f27e39fe732e9f663e698ea493cf6384f6c9f74a4a8da96d13d27bd3eb77313534ea4a37b265745377efdbcf87f4ed4f966ccb823d3b72a24be4d702e38d14a760c993c8902c4e1521f3b7061f3f7c0abe892d2e854708d3118594510458ae5d5263a5c5d7c142a467d72582d8300d4d0900ddb8ccfab9d2dc3cf508fc5b5283cda7125f1fd36b6eb694969f38c6f137d0ddd7fff67f7cff9bcb9fd7a339f97978f9bfab93af27df3f373e276f0f4f4ea2a0a364f4cae88ee9cfbefd6fb937ed1a4f7383db3eca4362d1e9e20b92eff7ad388379c23c3973e61221028823d409d4193184a68c100a882113974210290a813a83e162184a082460805441089cbbc01871ff005f4cf2e448e46f8d20b22293b72bcdb5a73b924e7f8b0661ab8f663ebecf8754f29a7823a2c926f4b0c31c49477d7d353ea1242d70f1c17ecefe8e92fcd1e0fe660f1fcc53e5d93d4c8473f9a49e7a28253f3cdef0183c669f6a279129bfc2883cfebf6af8d4bec8866579540dbc5585c000d5134845034a1126fd40abcf544af2cb5c476eeaaca4608faff67f877a1fd3cde6f0f81c3e8f279c4e5fb97c1e1f1b8fe007f27f5778bc9e4f40a010d742391343fc28afabc1e8af9b7b57c0d6bf911995e6a06de2ac5c00035c9a2c50354249bc6b055e7d42a0579cb5c4f6deaa3fd6ff1fc6ff9b973f5c7ba5f5cf8f5f1cdba726bfd79f367d1db874e9d0a0437e4c9d119b3c713f93fd7df05fe9e754fcce479c49f93b4e538a684fe27d13e49f3d8fd83bce1380e3393d816018627e18e4566be447fe9fc1ff4f794fe2f1bc6f07c0707dc709d7717c0f07c373c1cf03c4f4a028020d7211c4496ae9f3e78ccbd3751faf45878e27182c5ff0df210d842f7fb9fb5a0ca61f797cccb49ba7092c131f0c066b2126253a2d8371259)) (d 65 (wna 0x81081b81a1e7fd5a3a9ea3de8c1a7c34cc9f97465cc133305f0dd17d808ff5e63d3e7850bc8d10e2fc72fd9fea7d99d27e4c264f172698dce930f1127d4c882f1762ece53233cbd3279ec9c44217ce44b7ae0c1af9f93f40eba064ef26da9c8902491693612938a6448a6c4a585269936d8c6fdf24cef9e208802358840915a2baa9f43fd9fe1de87f4f379bc4e1f3b9c8ff4397c1e1f1f8fe04ff5f79bc9e8140218e84722244f7c7bf564a74fc7e638b9788be3cb9727a240df1fbedf72db2ca74e4904bf90f57b917ee7e978a312e4bca828895029dd12310977a634c4bd3fba347af0d497c72fd9fea7d99d27e4c264f17269899267499109293ea649178bb176231119e5e993cf64e49dc4420c4a6c5306eaa533e9ecf0e43a1941520ce53f8c63513d7c663c42388e7b7d9d327a3d21a9e90bd9e5345418b3fbcde6194e8a29e3c2192efa7b33a8304b94f50505d8e3e0a3d8e10503d248681848a81f01f82b054e13ba1a14eeb11a1f911219) (d 16 (wna 0x4240954247b32b47802e51ed64e06e827221f6adc62253f0470a647c1214fa3f67e1da1f4cd9b121cee4d2714bc0b8e3c7a827ebecd8ff8a3bf10da43de3cf8f3f0cda5ee88a366d021a7e6a059626cb17862321b33ebc964d9f65a187ebdf08cf19e7f9ecece0819010e7ac865727c6f2b51c9305428642f19ddc2111ff273e9e84388c55c551c5fb33fd33ba4f93f4c4c9e424e626924fa648522653e11245e2ec8571711bcbe65e4ee4c82693b711423f917d9968f1f445cf81b662e3b43323b43976d6d9a9cc964e263bb9050929d0ec1b890617f3adca7d17d2c169fbf8b42f9b92c6e8d70b535adf9d2d35862dd1ca4b128ade7cc264c0321af09ed3db8f81be9fd5f7caf93f4fe87c0fb8bbbf07e3f93f43e4fcb531f2281feef9df7be8e7e8e1e87c8795f4f7f870801a9c16c1bc0a397ecff53ecce93f2613278b934c4c933a4c884949f13448bc5d8bb11888cf2f4c9e7b2724ee221062536298378935deefc589c9e4301ced068f1390c4e2831921763bc7d8ce52887828114b8780dc48fa69ca9f42a9acfba6d6b3d4a26298d0c01854c6eb8e858609b19314304c47e53b4295c2b8bd71ae677fef185c08f42b5ced67a33c777d3f67e1da1f4cd9b121cee47fd497061c7891a49fafb369f284486603c72fe1efb34deba218bd405ebda02e55132af6f598a649347e9791384388de247ab9f4c9fa3069dc9993f2e8cb981e6a0bb953625dd18a3224d393948442b4f0408ce23) (wna 0x420aa0504511f91d1f67348b483e82209182059c9acf92bbdcb539f176a3932611232868cb3a59db8f304d13344c8ab8a93fd540826478f67b2749fa6262600b31e7d1eb326921e4fa6886e7d4c6f43dc18586e433383c577170e91363fc29f43f67e1da1f4cd9f223193364c88b2047e1c089a348efd7d9b409fa21bc87532d99991bf33784c78b88809b80af5e3e123406e5e2bc2acac87849d7e90389ee333237e66f158a72e22026e5c2035af1f091a0376b1d785643c2af5e1c21f17f73f3f9fb3ce93f5384e80a2ae4e179862f8de138825797d5651b8e1380c29fafce378d2d713277e18e2fd9bfd3989cfd3132759273490f4fa6886667c211a7a8ae0e124a43de5f32f3313227e089139c8fe3f3e7d9a34bcbea2a22e8595f52132e9088e9b671d0f464d2b86937c4869b97569f1e11e9fefa383977a18afcff27432f2f1e3532f5f6eefac1c7cd1891c88a3d31939a9af27a27cd77529954087ec7ec743eb0c733ec7b2e7f924a0428f28209a2a1f1c741024464b10e267ec5c3f1a1f58629af63da739ace10a3c8b186aa1fbf9e820488da0308d0e0780dcfd97d46a2f5428d32e90172449fd244911252e50a549d1c95163512224bf443e98e3fb2fd6368beac2c6ccbd1816c3035b130725442552f282aaa9e8e6562e368a006a4abf6224cbf4b04810307efdff3a392f4beac2d6ce9e5b17ab670222252a73424bda8129fdfb1314784844a04aa85e44b17eaa041323c7b3d93a4fd3131300598f3e8f59931b27d3374a3ea63701ee0c2c372199c1e27a4b8b87489b1fdf5fecff0fe87f5e7e7e2e03f7771fb939390fc17c0fc8fcfe09febfe7e8e902010ce8472234b76e3edfaba329c9f47d603e97485f7aa23d222a4adf37c8db7c714f14c50cbe7c87d2bd6c7bbe9e323ca096104e73c443ce27080f4fb8eafc8081452a180373ddf4f138c4f282586189cf110f88c4003d3ee33d7c4040a2960cc1be940117c4209c02c23ce8d7af3e2f4fcfee38b9f98debfa63ed317deef4fcf4b945793626d32f3e87a6bd4443d9a34046a90f2010233052c9a1e54b995493644d0e50474b6026e4321fa0502a1d6106252e2603781370343cffab4753d47bd1834f869993f2e8cb981e6a0be1ba2fb011febcc7a7cf0a1791a21c5f8e2ff667fe99df49fc9fe9e2793c5f273d270f27f4f44c3d3f93c8e2fb17d2ce7c227e5f3cbf277d3ac2b02c2f2ce8b729c498608751543444292504a00500b442ea04510ab50214c9f7d7f99fe1ef21fc9e378de1383e7398e2193e8f81e0f848ef013fede37a5014010b238841514c8960dde3df575a9a7c7c8c5f0fbc9a90f2e50958fdede936d294cfe738cbdf43992ff77ea31c8f960d27a6246796209a0f12c514428dfbc7b5e17bff1243)))))))) h (by decide +kernel)
theorem uCjM {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49:ℤ}
 (r0:weu x33 x10)
 (r1:wdV x33 x10)
 (r2:0<=x34)
 (r3:wpb x34 x33 x45)
 (r4:wk6 x34 x33 x45)
 (r5:wuj x36 x45 x33)
 (r6:wqZ x36 x10 x45 x33)
 (r7:0<=x37)
 (r8:wiO x37 x45 x10 x8)
 (r9:bZx x37 x45 x10 x8)
 (r10:weu x37 x26)
 (r11:wjT x38 x33)
 (r12:wvy x38 x33 x8 x30)
 (r13:zFz x38 x33 x8 x30)
 (r14:wdH x39 x8)
 (r15:wdH x39 x38)
 (r16:wqK x39 x8 x38)
 (r17:0<=x40+x49+x2)
 (r18:woR x40 x49 x2 x29 x3)
 (r19:zsu x41 x43 x49)
 (r20:0<=x41+x0+4*x3)
 (r21:zbz x41 x43 x49 x0 x3)
 (r22:wiO x35 x45 x10 x8)
 (r23:bZx x35 x45 x10 x8)
 (r24:weu x35 x11)
 (r25:wdV x35 x11)
 (r26:we7 x8 x12)
 (r27:woy x2 x3 x13)
 (r28:wwy x28 x48 x14)
 (r29:wjT x5 x15)
 (r30:wjT x6 x16)
 (r31:wjT x7 x17)
 (r32:woy x28 x48 x18)
 (r33:zTw x28 x48 x18)
 (r34:wwQ x15 x19 x20)
 (r35:wwy x2 x3 x21)
 (r36:qna x2 x3 x21)
 (r37:we7 x21 x22)
 (r38:web x21 x22)
 (r39:we7 x15 x23)
 (r40:web x15 x23)
 (r41:we7 x14 x24)
 (r42:web x14 x24)
 (r43:we7 x16 x25)
 (r44:web x16 x25)
 (r45:0<=x8)
 (r46:0<=x30)
 (r47:wnY x8 x30 x42 x47)
 (r48:wik x8 x30 x42 x47)
 (r49:weQ x45 x42 x28)
 (r50:wed x45 x42 x28)
 (r51:0<=x33)
 (r52:wdV x33 x45)
 (r53:wgw x10 x31)
 (r54:wdf x32 x34)
 (r55:0<=x47)
 (r56:0<=x49)
 (r57:who x42 x9 x0)
 (r58:wed x1 x9 x29)
 (r59:ww0 x45 x33 x10 x8 x2)
 (r60:wed x36 x8 x2)
 (r61:whN x42 x28 x8 x2 x26 x1)
 (r62:wdH x43 x39)
 (r63:wdf x43 x39)
 (r64:wiF x43 x3)
 (r65:wkO x44 x40)
 (r66:zf2 x44 x41)
 (r67:0<=x28)
 (r68:0<=x44)
 (r69:0<=x3+x31)
 (r70:wiF x43 x2)
 (r71:wnn x5 x31 x8 x2)
 (r72:wqo x5 x31 x8 x2)
 (r73:wlJ x6 x42 x28 x32 x8 x2)
 (r74:wmP x6 x42 x28 x32 x8 x2)
 (r75:wki x4 x42 x28 x3 x8 x2)
 (r76:wk9 x4 x42 x28 x3 x8 x2)
 (r77:wj1 x7 x42 x28 x48 x8 x2)
 (r78:zbh x7 x42 x28 x48 x8 x2)
 (r79:wjW x5 x6)
 (r80:wjW x6 x5)
 (r81:wh8 x5 x6)
 (r82:wfS x4 x7 x6)
 (r83:wfS x7 x4 x6)
 (r84:wfS x6 x4 x7)
 (r85:wh8 x29 x49)
 (r86:wdH x28 x29)
 (r87:wdf x28 x29)
 (r88:wdH x47 x0)
 (r89:wdf x47 x0)
 (r90:zjT x32 x44 x42)
 (r91:zRG x44 x32 x42)
 (r92:wdH x48 x49)
 (r93:wdf x48 x49)
 (r94:zN2 x31 x44 x8 x9 x42 x12)
 (r95:wsp x2 x3 x13)
 (r96:zfY x28 x48 x14)
 (r97:woF x5 x15)
 (r98:woF x6 x16)
 (r99:woF x7 x17)
 (r100:0<=(-8)*x18+x46)
 (r101:xuG x15 x19 x20 x27 x17 x16 x21 x22)
 (r102:qoJ x15 x23 x16 x27 x17 x14 x24)
 (r103:xqJ x16 x25 x15 x27 x17 x14 x24)
 (r104:0<=17*x31+(-1)*x32+(-20)*x44+2*x8+10*x9+(-3)*x42+6*x12+x48+2*x2)
 (r105:0<=7*x31+(-1)*x32+(-7)*x44+x8+3*x9+(-1)*x42+2*x12+x2)
 (r106:0<=2*x31+(-1)*x32+(-1)*x44+x9+2*x48+(-1)*x2+x46+4*x27)
 (r107:jPQ x31 x32 x44 x8 x9 x12 x2)
 (r108:0<=-1+(-2)*x31+x32+x44+4*x9+(-2)*x42+(-1)*x8+2*x12+(-2)*x48+x2+(-1)*x46+(-4)*x27)
 (r109:wyk x48 x18)
 (r110:wmN x10)
 (r111:(0<=x45+(-1)*x10+(-1)*x8+(-1)*x11+(-1)*x42+(-1)*x28+x9\/0<=-1+(-1)*x45+x10+x8+x11+x42+x28+(-1)*x9))
 (r112:xiN x48 x18 x14)
 (r113:bZQN x25 x27)
 (r114:(0<=-1+(-1)*x5+x15+(-1)*x23+x6\/0<=x5+(-1)*x15+x23+(-1)*x6))
 (r115:bZV x22)
 (r116:(0<=x33+x5+3*x15+2*x8+(-1)*x42+(-1)*x47+(-1)*x28+(-1)*x31+4*x2\/0<=-1+(-1)*x33+(-1)*x5+(-3)*x15+(-2)*x8+x42+x47+x28+x31+(-4)*x2))
 (r117:(0<=2*x15+x8+(-1)*x42+(-1)*x47+x10+(-1)*x31+x2\/0<=-1+(-2)*x15+(-1)*x8+x42+x47+(-1)*x10+x31+(-1)*x2))
 (r118:woo x37 x26)
 (r119:bZa x0)
 (r120:(0<=1+2*x8+(-2)*x42+(-1)*x47+x5+(-1)*x31+2*x2\/0<=-2+(-2)*x8+2*x42+x47+(-1)*x5+x31+(-2)*x2))
 (r121:xiN x24 x48 x18)
 (r122:Xgo x33 x10 x37 x8 x26)
 (r123:bZa x13)
 (r124:(0<=x33+(-1)*x10+x3+5*x13\/0<=-1+(-1)*x33+x10+(-1)*x3+(-5)*x13))
 (r125:wgM x17)
 (r126:VIk x28 x48 x18)
 (r127:wgM x13)
 (r128:bZa x24)
 (r129:woo x18 x24)
 (r130:wn7 x14 x24)
 (r131:wgM x23)
 (r132:wn7 x8 x12)
 (r133:bZa x14)
 (r134:bZa x26)
 (r135:znd x10)
 (r136:(0<=4+(-1)*x8+(-1)*x2+(-2)*x15\/0<=-5+x8+x2+2*x15))
 (r137:bZa x12)
 (r138:wj2 x13)
 (r139:(0<=-1+(-1)*x2+x3+x13+4*x21+(-1)*x22\/0<=x2+(-1)*x3+(-1)*x13+(-4)*x21+x22))
 (r140:zhZ x13 x22)
 (r141:wqL x10)
 (r142:(0<=-1+(-2)*x24+x28+(-1)*x48+(-1)*x18\/0<=2*x24+(-1)*x28+x48+x18))
 (r143:(0<=-1+(-3)*x24+x28+(-1)*x48+(-1)*x18\/0<=3*x24+(-1)*x28+x48+x18))
 (r144:bZV x23)
 : False := by
 have r:present (jYc x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49) VH5:=⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,r12⟩⟩,⟨⟨r13,r14⟩,⟨r15,⟨r16,r17⟩⟩⟩⟩⟩,⟨⟨⟨⟨r18,r19⟩,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩⟩,⟨⟨⟨r27,r28⟩,⟨r29,r30⟩⟩,⟨⟨r31,r32⟩,⟨r33,⟨r34,r35⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r36,r37⟩,⟨r38,r39⟩⟩,⟨⟨r40,r41⟩,⟨r42,⟨r43,r44⟩⟩⟩⟩,⟨⟨⟨r45,r46⟩,⟨r47,r48⟩⟩,⟨⟨r49,r50⟩,⟨r51,⟨r52,r53⟩⟩⟩⟩⟩,⟨⟨⟨⟨r54,r55⟩,⟨r56,r57⟩⟩,⟨⟨r58,r59⟩,⟨r60,⟨r61,r62⟩⟩⟩⟩,⟨⟨⟨r63,r64⟩,⟨r65,r66⟩⟩,⟨⟨r67,r68⟩,⟨r69,⟨r70,r71⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r72,r73⟩,⟨r74,r75⟩⟩,⟨⟨r76,r77⟩,⟨r78,⟨r79,r80⟩⟩⟩⟩,⟨⟨⟨r81,r82⟩,⟨r83,r84⟩⟩,⟨⟨r85,r86⟩,⟨r87,⟨r88,r89⟩⟩⟩⟩⟩,⟨⟨⟨⟨r90,r91⟩,⟨r92,r93⟩⟩,⟨⟨r94,r95⟩,⟨r96,⟨r97,r98⟩⟩⟩⟩,⟨⟨⟨r99,r100⟩,⟨r101,r102⟩⟩,⟨⟨r103,r104⟩,⟨r105,⟨r106,r107⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r108,r109⟩,⟨r110,r111⟩⟩,⟨⟨r112,r113⟩,⟨r114,⟨r115,r116⟩⟩⟩⟩,⟨⟨⟨r117,r118⟩,⟨r119,r120⟩⟩,⟨⟨r121,r122⟩,⟨r123,⟨r124,r125⟩⟩⟩⟩⟩,⟨⟨⟨⟨r126,r127⟩,⟨r128,r129⟩⟩,⟨⟨r130,r131⟩,⟨r132,⟨r133,r134⟩⟩⟩⟩,⟨⟨⟨r135,r136⟩,⟨r137,⟨r138,r139⟩⟩⟩,⟨⟨r140,r141⟩,⟨r142,⟨r143,r144⟩⟩⟩⟩⟩⟩⟩⟩
 exact (xt7 79 uCoM (xt7 23 uCoN uCoO)) (load r)
private def wlb:=tree85 d (rL8 [qk1,qiE,qDT,qoX,qu3,qU9,qMC,qXW,qSW,qsS,qUN,qTb,qBs] qk1).get (rL8 [((fun t=>jU (t%268435456) (t >>> 28))),(uRD),(uNW),(s 6 12 6),(uXX),(uDi),(uJm),(uMq),(uC2),(uQd),(uBd),(uHH),(uJ2),(uJL),(uG9),(uLf),(uXD),(uIM),(uHi),(uJx),(uFp),(uD1),(s 6 11 6),(uHM),(uA8),(uPH),(uOj),(uAc),(uGl),(s 5 10 7),(uG1),(uIr),(uEm),(uDM),(uXO),(uMU),(uA5),(uEZ),(uCy),(uFo),(uOy),(uLL),(uPV),(uFe),(uCz),(uVJ),(uF),(uOB),(uDC),(uH0),(uEO),(uE9),(uGc),(uSd),(uGv),(uPA),(uNH),(uFg),(uRW),(uKQ),(uVO),(uIP),(uBY),(uEY),(uPO),(uUB),(uKI),(uLl),(uDA),(uFG),(uBW),(uM4),(s 7 11 6),(uE),(uJT),(s 4 14 23),(uHe),(uJK),(uX5),(uOo),(uI7),(uLe)] ((fun t=>jU (t%268435456) (t >>> 28)))).get ((fun t=>jU (t%268435456) (t >>> 28))) 7 4 7
theorem uCjN {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46:ℤ}
 (r0:weu x31 x10)
 (r1:wdV x31 x10)
 (r2:wpb x32 x31 x42)
 (r3:wk6 x32 x31 x42)
 (r4:wdf x34 x10)
 (r5:wuj x34 x42 x31)
 (r6:wqZ x34 x10 x42 x31)
 (r7:bZx x35 x42 x10 x8)
 (r8:weu x35 x24)
 (r9:zfW x36 x31)
 (r10:wvy x36 x31 x8 x28)
 (r11:zbD x36 x31 x8 x28)
 (r12:wdH x37 x8)
 (r13:wdH x37 x36)
 (r14:wqK x37 x8 x36)
 (r15:woR x38 x46 x2 x27 x3)
 (r16:wpJ x27 x33)
 (r17:we7 x8 x11)
 (r18:woy x2 x3 x12)
 (r19:wwy x26 x45 x13)
 (r20:wjT x5 x14)
 (r21:wjT x6 x15)
 (r22:woy x26 x45 x17)
 (r23:zTw x26 x45 x17)
 (r24:wjT x4 x18)
 (r25:zqa x4 x18)
 (r26:0<=x14+x18+(-2)*x19)
 (r27:wwQ x14 x18 x19)
 (r28:wwy x2 x3 x20)
 (r29:qna x2 x3 x20)
 (r30:web x20 x21)
 (r31:we7 x13 x22)
 (r32:web x13 x22)
 (r33:we7 x15 x23)
 (r34:web x15 x23)
 (r35:0<=x8)
 (r36:0<=x28)
 (r37:wnY x8 x28 x39 x44)
 (r38:wik x8 x28 x39 x44)
 (r39:weQ x42 x39 x26)
 (r40:wed x42 x39 x26)
 (r41:0<=x31)
 (r42:wdV x31 x42)
 (r43:wgw x10 x29)
 (r44:wdf x30 x32)
 (r45:0<=x44)
 (r46:0<=x46)
 (r47:who x39 x9 x0)
 (r48:wed x1 x9 x27)
 (r49:ww0 x42 x31 x10 x8 x2)
 (r50:wed x34 x8 x2)
 (r51:whN x39 x26 x8 x2 x24 x1)
 (r52:wdf x40 x37)
 (r53:wiF x40 x3)
 (r54:wkO x41 x38)
 (r55:0<=x26)
 (r56:wdH x0 x33)
 (r57:0<=x41)
 (r58:0<=x3+x29)
 (r59:0<=x40+4*x2)
 (r60:wnn x5 x29 x8 x2)
 (r61:wqo x5 x29 x8 x2)
 (r62:wlJ x6 x39 x26 x30 x8 x2)
 (r63:wmP x6 x39 x26 x30 x8 x2)
 (r64:wki x4 x39 x26 x3 x8 x2)
 (r65:wk9 x4 x39 x26 x3 x8 x2)
 (r66:wj1 x7 x39 x26 x45 x8 x2)
 (r67:wjW x5 x6)
 (r68:wjW x6 x5)
 (r69:wh8 x27 x46)
 (r70:wdf x26 x27)
 (r71:wdf x44 x0)
 (r72:zjT x30 x41 x39)
 (r73:zRG x41 x30 x39)
 (r74:wdH x45 x46)
 (r75:wdf x45 x46)
 (r76:wsp x2 x3 x12)
 (r77:zfY x26 x45 x13)
 (r78:woF x5 x14)
 (r79:woF x6 x15)
 (r80:woF x7 x16)
 (r81:0<=(-8)*x17+x43)
 (r82:xuG x14 x18 x19 x25 x16 x15 x20 x21)
 (r83:xqJ x15 x23 x14 x25 x16 x13 x22)
 (r84:0<=17*x29+(-1)*x30+(-20)*x41+2*x8+10*x9+(-3)*x39+6*x11+x45+2*x2)
 (r85:0<=9*x29+(-1)*x30+(-10)*x41+(-1)*x8+4*x9+(-1)*x39+6*x11)
 (r86:0<=2*x29+(-1)*x30+(-1)*x41+x9+2*x45+(-1)*x2+x43+4*x25)
 (r87:jPQ x29 x30 x41 x8 x9 x11 x2)
 (r88:0<=17*x29+(-3)*x30+(-16)*x41+(-1)*x8+10*x9+(-5)*x39+12*x11+2*x2)
 (r89:0<=-1+(-2)*x29+x30+x41+4*x9+(-2)*x39+(-1)*x8+2*x11+(-2)*x45+x2+(-1)*x43+(-4)*x25)
 (r90:wyk x45 x17)
 (r91:(0<=-1+(-1)*x5+3*x15+(-1)*x25+x23\/0<=x5+(-3)*x15+x25+(-1)*x23))
 (r92:bZV x19)
 (r93:(0<=-1+(-1)*x36+3*x31+x8+(-1)*x39+(-1)*x44\/0<=x36+(-3)*x31+(-1)*x8+x39+x44))
 (r94:(0<=-7+(-1)*x45+(-8)*x17+x22\/0<=6+x45+8*x17+(-1)*x22))
 (r95:(0<=-1+(-1)*x26+3*x13+x22+(-2)*x17\/0<=x26+(-3)*x13+(-1)*x22+2*x17))
 (r96:Xbf x13 x45 x17)
 (r97:(0<=-1+(-1)*x26+2*x13+(-2)*x17\/0<=x26+(-2)*x13+2*x17))
 (r98:jhg x26 x45 x17 x13)
 (r99:(0<=-1+(-1)*x5+x14+x4+(-1)*x19+(-1)*x6+x39+x26+(-1)*x8+(-2)*x2+(-1)*x41\/0<=x5+(-1)*x14+(-1)*x4+x19+x6+(-1)*x39+(-1)*x26+x8+2*x2+x41))
 (r100:bZa x12)
 (r101:zhZ x12 x21)
 (r102:xPW x26 x13 x22)
 (r103:bZV x23)
 : False := by
 exact Gap74.uci (jYX x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46)
  (efAq (l (q (qu9~wfP))) (l (q (jV1~wgg))) (l jV4o) (l (o zGM jV4p)) (l (q (whp~jVB))) (l (q (Xl3~jV1))) (l jV4q) (l (o zNv (q jV4r))) (l (q (qTB~woK))) (l (q (qUx~qSZ))) (l (q jV4s)) (l (o (q (xtM~qUZ)) (q jV4t))) (l (q (wfR~jVA))) (l jVix) (l jV4u) (l (o (q (wip~wtB~jVH)) (q (wip~jVm~jVP)))) (l jVha) qUr (l (q (zG0~qmz))) (l (q (VJU~zky))) FiP VWo (l (q (VJU~xFo))) (l (q (a (a (a (k 7) jVs) wlk) xHj))) (l (q (a (v 4) zMR))) (l (q (xMu~zEo))) (l (q VPy)) (l jV4v) (l (q (zG0~zMt))) (l (q (XiV~zMn))) (l jVis) (l (q (jVL~wlj))) (l (q (zxo~woi))) Xgh XjB woe zoO (l (q (VJD~wpz))) (l jV4w) (l (q (XnQ~wuu))) (l (q (VHz~wtZ))) zjZ (l (q (jV1~zuL))) (l (q (wfP~jVd))) (l (q XcS)) qo9 jpd (l jV4x) (l jVpA) (l jV4y) (l jV4z) (l (q (a (a (a jVpM (v 2)) jVf) (v 1)))) (l (q VqT)) (l (q (xJg~wmg))) (l jVsm) zfM (l (q (a (v 0) jV4))) xti (l (q (a (v 3) jVd))) (l (q (wh6~wmr))) (l (q jVpB)) (l (q jVpC)) (l jV40) (l jV41) (l jV42) (l jV43) (l jV44) zMC zq7 (l (o zrk jeR)) (l (q (jVs~jVX))) (l (q (a wpz (v 0)))) (l jV45) (l (o xBn jV46)) (l (q (wlk~wtB))) (l (q (wok~wps))) (l (q (zQs~zUO))) (l (q (jVs~wlk~zuz))) VNX XfR (l (q (jVF~zeU))) (l (q (xFo~wlm))) (l (o (q (VPy~jVv)) (q (jCT~jVS~wlH~jVv)))) (l (o (q (FBD~jVK~jVv)) (q (jCT~jVL~wlj~jVv)))) (l (q (a (a (a (a (a (a (a (a (m 17 jVd) jVy) (m (-20) wia)) wf8) qHV) (m (-3) wgW)) qfk) wlk) jV7))) (l (q (a (a (a (a (a (a (m 9 jVd) jVy) (m (-10) wia)) jVA) wwG) wjc) qfk))) (l (q (a (a (a (a (a (wuL~jVy~wnS) (v 9)) qeF) jVH) wlm) qPF))) (l (q (a (qAV~zay~wnS~qoz~zNE~jUR) (v 2)))) (l (q (a (a (a (a (a (a (a (m 17 jVd) qn1) (m (-16) wia)) jVA) qHV) (m (-5) wgW)) (m 12 jVG)) jV7))) (l (q (a (a (a (jV47~wwG~zYA~jVA~wgh~qDY) (v 2)) wpe) qAY))) (l (o (q (VeF~jVg)) (q (wlk~jVT)))) (l (o (q (zTT~zJb~jV9~jVU)) (q (a (a (a (v 5) zAd) jVv) jVR)))) qHc (l (o (q (a (a (a (a xtM (m 3 jVt)) (v 8)) wjc) wpz)) (q (wgG~VhU~jVA~wgW~woz)))) (l (o (q (zeH~wok~xFo~jVO)) (q (a (a (a (k 6) wlk) xHj) jVb)))) (l (o (q (zII~zVo~jVO~wjq)) (q (jVV~zO3~jVb~wkN)))) (l (o (q (zWY~wok~wjq)) (q (jVL~wlk~wkN)))) (l (o (q (zII~whA~wjq)) (q (jVV~wir~wkN)))) (l (o (q (xNJ~wok~wjq~zO3)) (q (qEl~wlk~wkN~zVo)))) (l (o (q (a (a (a (a (a (a (a (a (zTT~jVK) (v 4)) jVi) jVQ) wgW) jVV) jVA) jV8) wnS)) (q (a (a (a (a (a (a (a (a (a (v 5) jVq) jVY) jVh) (v 6)) wjc) jVs) (v 8)) jV7) wia)))) zh9 (l XmO) (l (o (q (zII~jVL~jVb)) (q (jVV~jVk~jVO)))) xRG)
  (d 67 (d 54 (wlb 0x149687c13348bbdc0d0347f105e6f7034d406d483053ebccde6efbb12269a671e1e01e0d35a3e099a45d6e2681a3f882f37b81a6a036a41829f5e66f367dc8e489a699c787a0783696cde07c117a3ef0d8e1698156d1d80375f205af55b356d3c68372b97545f1e14735242180e2820d) (d 90 qk1 (d 6 (d 11 (wlb 0x3d7195498837d279ffc14d6cdbc341a6d330618d9b48c9b24b1b6c33870ed668f454cecfe1f8eeae10e102dfa7dfe9f827f93c7bbf9de3cb7d320757be273de84c45a2a7553d5ef0b01612cf953ef7757de0bd77a27f153c5ef0b116132cf4ecc8d837dfe5febf23cd7f17997f33043c2de871bc8306c88769782008123d21e50f9ebabde7797e0f825e0822108f9188b233bfc7faf93ccfe1e7f49823c1bd1c5e430594ccde08041b923ca3dad44aef3797c4de087f74588982fe20c038c512c70981a2bab0d3626610259e92fd423d74beac2cf94dc7ad149dcd3b7374fdf15acd8a394e5df87227df6f7e4ea8d592f2a0a428414c5b6a449676d4cd3bf5346218b3f86623bacab6d2575797c398184407e07a2fcbe43a2e2a72da20ccddfd217a21ccdc4c13221f33e1617ab86af821c4dc4c53233c33de622887f8d91e1e33e794980cf3269e002b11ef838d32310108acab8be184fdea221808c2310508bc2f7620c434422880e6f8e3d395265c49b01b4446c55e0c58a3214520d91b9d7a1e8d04493873621e86e8f80e094ccb0992981e179b81be4fc5993bf5a3e59f4ddc9a3b65267f78c2efe88ef2f1fe30b9843089ff7bd0f5f791f665e5a3d6173bc161865e2e04e6ee0121cd110bae5de98240ff0191160bb83ee18e98240f926f01f022f23ee86c384a5ac2602adc300372f93d5b1ab72340dd45ca8be3e14745242200e92f259e4b88b260c2e5ec5a713a9ee61a484210d524a509a2a13aa2753c88b9486e3b6497648bc183a84a5a815a2932223082f48f8a4cf810289a80dbe04d03560bba4d820ac228ffa393a2bb408f813620a3343c2080e7c5267c0aaea836fa306ac1b749b04158452bf4fa2db408f813620a334361e00e37) (wlb 0x3975980d4989957c9f9dfc4fc9fb90f30e940a9df3b1da31cec9b8a7da3b43159bb8aa8e5c2a1f702cfc7fb37d8f39d7c8fdc6a22c1aeec2adf6061495b1ec25e568f065a4ec2768e6076fd9d863120a3c3ae863c3cb09c8280d4c07603d3127ae4c9bef855e3b42d4afabc12bc7c7973f47c4384af2c2a5bfd468351e687d3f51f7906f5c9d9eedb9a2d48b2678b4d510465693ae2409032e206b7c09a066fd675b3c2b93571e1798e5f63343d1eeae17059dcc9b0208a6d8a72817589fd3669f7e52bb5d8a487a08840abe2297e4009423e21aa6068af05800c45f61080ae0816f88eab2595897d483c17d397a9da2f65e1414a4148863d9785380b593f8f31e08ffab299def2361f15f854cdd26b130da55cab89502a4b4c50c1eeb8153400adbe0f307882beed5ca9ed6f826127342c2480e5f63339a2dab85c1677328c5594e502eb178a98c826e295daec5239a08840ae4d610503342480f2baac3487c13348bbdc0d0358a71105e6f7034d406d4833fbccde6efbb12269a671e1e01f4caf5f70afc9fc3faf0f4a0f2fc13cd7c78fe3c3ee3e6fafbafb3991b0bc3d5f8e125252a2380fb4be0edf1b1ea714e14cf910ce612433c4969c90a72e2db7e486c97df2954e6e9c7a3a29476f834868295e18824322e80ec937589497c3c0c797e2e9a2e8ef64f84c132ad6a709913e1337427561c260200895399846298808af893f1d3345ca6138444236262d94f9427e9e47fac749f69f1309915c4d3be2649f133e813eafc4c08044ef9ea831d2090fe73699b1ccc08ae6362a93f09f09a3d9e10513448bd9e138318cf0b992f0853a194f8e9a65713b86c4bba3d8d994c22fdbc1df7e7857722f917b1445234bc51a3c50716b229c288bae86c506681a09e8f6deb7a0e84edc8d514ed2aed50668763191f7d8427cef9f4ef207a3c278371ede5ef99ae8bd458372de40c7b5f35c2c05c277cdb02d9c13831e9c4c787a4eeeb85c762e90f2baca3005120d0025611830684201046680708d30020ab0c4708950b807c1b0fea924d)) (wlb 0x195897d840d498fcd842db25c36eec0898f3118ab4624e073c918a4c88de075f318188f6012493f89bc479f3bb071228b0f8190414d21bae615d600cf644a311e225190278e3cf2091e80488f9f5c912c4c79a1921f2ff256cc5157e0f80b1ebe0baf1f151f9a6b78a6d863e4fafce5626e78e218aee97f57bfbe25ef009fb79f05ef3a2bdf82072fef0fefcc0e412f2effc42b2eff42156215810f0ed79f8e12f09af0effce215618434363580ee1f03cbc9e83859a48ec557502f21d99854ccc8285e1cf10b3cc5921bade28fd16605b65e1f1f73e4c95ab2de36f011e0fc1fdf18c171be61486ab3d36613e9a7be5758029ec89476bb39370894641bb3ac62091e8048bb91e624de6864880af9c10e30a29ace244b0225bb167074d7ef7a4d7bf3522721a29af66a3c9aeb9dcc2adb69a29a43d3654f0924a9e1dcd3b982f1ed926476f3513523d049d1ff6fd4c54c1250bcaa48e4ab8f55f9deff47889c37ce8f3baeab0d6d808154d93d2984f156aacc84a7b36fae1013504d216fcc4c7e4a48aaa7c2e280582204612a3c11828a3db0b21f4c7bfc4c4153c3e18998f4db071c750a147cc4db2738b0c621453053f3ed48c2040838e0a22ad82c88a89f8e490bf77af7e9d9e0297a76d3aee789af625bea632be04015bebdaf6509e7a98f91fb85a162089681404fd0ade840090f8bc038fc7be973d47e3d38d24c0a51e7388784d07ee9423671485c9ba7e93efe66114f99993e95c11e3a496810093c4ae4ae228135027f7cc661902392008c4b1138898978a3d716e30f9f1accf933478c5048f9f04e904278f926d024d0da9204e48916230b24cdb423682d08c9dd263e6264df8ac13a3254d9840bd3f04be9e0a7a37d2e0c78dc054c442614826c3ce2d87adc0df7bafb1f45353c61e315fdc4df22724e2fd5f8fa26979a1529c90fd10a4443534524c30c0abc0853bd33e1f8a8e89895220a3f421803432ca48ac0785f6d9d494febbf1fc9af2ed0b423eaf234679f5f47d47a0292e31e12bb7f410ba68351e687d3f4b47ee8d3b24af79a2d48b48b8a31faa93780699620d5e882a80da80358fc9ea90fe14a1f00c050a8629a0620f489f3d1db706f118093c91288c926a14f9124d1bc28620480a3cc0913f26e479ed664c4132241fe3d994cfc1e7e9d2343cc242ee1120e26094ed84e10160b8f9a7323af2bc2908c9700c135382200f256c797c3a29218742e310c18603954f0460862040e87eb7060c445261a80e2fcfd3d23ae1c19f33302a30d8dcc1d68ff0ce1a790edd8927c78667b90212c192d016a121b0247798fd2b3c0356ef4415406b802e243e4f490bf184c738c0a0a9dac4c6981c6fbaac24d)))) (d 93 qDT (d 102 qMC (d 16 (wlb 0x189697d854d7d35efd1e0af68a91a641b359f527e6d2ea29125dd1e44d7da219c6e382d9c8fe93ee136c8700449f299cebf812f91124566593f1e84b5701b2fd7e304ca1025cac5c279622645e0c23f53ecb6e66114f998c449f4aece8806afcfcae461a039e84a04f32fdf32ca96dfe84e22444f0fd727efa71e0c93f539866797ae05a5e4d0856deb99022971c470341afee9d3302d9c51e24c3f9549c7cf5ee7b544bc2269705c084e3ce238a2f6712686c3870b1c538215ba1b4d7ab0082457f137c47a390e1a6d53ac22ec2f24d970183d90c41dfe49ff27fd4f89da27f89f327f84e0626121e4f9a7b59806006014781d128f06264c4e42a02abcf9cf88f81cb883f16601841854614603a8a2239c1ef979e4de11d924a75d8f400186c650e92d9e89089a80502909e0a314381d00e3fc93fe4ffa9f13b44ff13e64ff09c394121e4f9a7b598060060e08518f28f2a8e982abcf9cf88f81cb831f1660184189828a2233c0f6e7539fa277ec4262708233328231c6e9806be051dc0514a9c362cfc279ec25164048ea221bfe3c3fc7fa7b1fc3cfe8f0f81fe3cce5732f808046e5f1fa7a15de6f2783c0be04200125d1622425f9c6fd6f3fd56f3a66f180dc29e616352436968dc218372535fa1a5a0a610c48c84a25c4f223bee7efd96c7c1210d3b605847eca512e4256281db4fc0b4cb915aea0050b758d037efd6d3d2095aba0140f586b36a22dbdec4ff7562d400168d87c7502160bbcf117c9cdfc7d071f7c17426e2f1e2cc303cc703ef09b88caf3e982659cc330c9e7262cfacfa26ef9f03ca64993b322d3bf7c9cdfc7d071f7c17426e2f1e2cc303cc7050f09b88caf3e982659cc330c9e7262cfacfa26ef9f03ca64993b322d3bf9c3faebefcd1d7c3c2c7dc99c2b9f363232427b2426aeabb33ef3ef2e707531f24444f322339e6ffbfcfd0fa3beff81f1de2fd2b852f7fd1b83f633fa979a5e858974240dff7f4f43e81082004be27baf9c3faebefcd1d7c3c2c7dc7ec1c2b9f363232436426aeabb33ef3ef2e707531f24444f322339e37faffcfa1f8efdfc9f3bcbf1e67cae2979f7c9b70fdbd2f697c2c97264847fdcfa43f02208025e27b8f0e5521c7daf7c4bc1eb25c0838104e3c710e245ec71486e0bdaca1c49c0b2158cb121b984b840883fe2dc4d8882f6563b8b8dfb65c0f7f1fd3b1f873f470f03f8e662a1665e00193c7d3e15dcdc9c1c0bc33b87257e73fa7dfb53e59f421c0be224627189c3871a35537b064c0b8e119e886cdbbf59fe2a6c0091284216d00112904a4220435fb34fc300bb860d78377ede865fa42f467e0589df9ee54c077ed17b2b7432e841e97f9640c928bccca8d69ac0719dfe65f232fd1dd7f098439b59859c0cf0d403f7e5bf473d1570144ef97647c3bac63651d5b282210df896036918cc630d53cefe5be6d9f9f346d5da98a6d38b1e706768cdf819ba1848872f57164b16491322e0e13fd3cec38b142f870cfe70fe9f7ed4f967d08702f889149c5271e346ac6f60c9817299e8866cbb7f7e6233da35bf81c762f4a84b5fd1a0f633e96993a10950c0dfdf4f3dd12f87ec7c32bb8aa47) (wlb 0x18969954933f1b7be57e4c80d2e99e4c8991f323c881b8f0d13293083132831b4f9799e7c4f91b9373f326e64949bda0a0fb3e22f4ded97d81843c394c4820ecc48502404e2286442883c28ddcf44222c1c09e1651f90c56c2d7fedf3e7c1b37bc1b466cd34dcb9b46cb734c3d0f5352dc8c26d50c14d1ef3f1c0bf86c3714c3d580a24e2abbf157f9f80c9e3d7f2f2f1fd19dc47f5b65377703019365376db2639f5fe72bc4dcdc0c865e23d0e25feaf7fa5f12f7c2bd6ebf05ef9298af7f081333f38877f0a405e8f4f9181c430218443397a7f10cf19e02f6bafe3cbc141f0f4f8181c430a18be1a9343c3e80fbcc508b9149cf314ba713f9151a228bca47a2434a66a2ea2eda2f7a93f3faf14092344508b88bfe27cfe2d7ffce7f06f37bf06f466f34f5b72edb4032df34f1121124d72df23326d743314f47bf1e5f262ff86f0df14f1125832703e6b232cef147fe9e7ff27f013974ffc9fcbbbff40e481f1dff5a72e69a60c971e903e1840c250392e3db81c99be7d3ff8c7f1b782e3c207c3091849d0321aa243a3b80f17eaef7caec212f5de15d9eaee9fb99571bedf32ef24db2d25b1702e2f72d96dfb93493f5df1a284531b2c25b1712e277b231cde7ac7f1278068060c5f45a0099b3f93e0688fe12cce2c0e78000824c1ac002c19608260960418283042a0c80258002e00ba481602bac12840480058002fc28cbe0ca01b968ede2b4becdb6a0771f8de7e158d897e27214cae38a4e2d6c0d482c45fb74e074d50af4ed5d4856546856a043ba73f38a51c8856142fc06146352c2700e8100d0c7260549f83403000c210c29a0848eeb039002a11c1b800e40e207283a6200c02a362198898a873b83a40aa062718887f1fc38aa27)))))
  ⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨r16,⟨r17,r18⟩⟩⟩,⟨⟨r19,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,r25⟩⟩⟩⟩⟩,⟨⟨⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨r30,r31⟩⟩⟩,⟨⟨r32,⟨r33,r34⟩⟩,⟨⟨r35,r36⟩,⟨r37,r38⟩⟩⟩⟩,⟨⟨⟨r39,⟨r40,r41⟩⟩,⟨r42,⟨r43,r44⟩⟩⟩,⟨⟨r45,⟨r46,r47⟩⟩,⟨⟨r48,r49⟩,⟨r50,r51⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r52,⟨r53,r54⟩⟩,⟨r55,⟨r56,r57⟩⟩⟩,⟨⟨r58,⟨r59,r60⟩⟩,⟨⟨r61,r62⟩,⟨r63,r64⟩⟩⟩⟩,⟨⟨⟨r65,⟨r66,r67⟩⟩,⟨r68,⟨r69,r70⟩⟩⟩,⟨⟨r71,⟨r72,r73⟩⟩,⟨⟨r74,r75⟩,⟨r76,r77⟩⟩⟩⟩⟩,⟨⟨⟨⟨r78,⟨r79,r80⟩⟩,⟨r81,⟨r82,r83⟩⟩⟩,⟨⟨r84,⟨r85,r86⟩⟩,⟨⟨r87,r88⟩,⟨r89,r90⟩⟩⟩⟩,⟨⟨⟨r91,⟨r92,r93⟩⟩,⟨r94,⟨r95,r96⟩⟩⟩,⟨⟨r97,⟨r98,r99⟩⟩,⟨⟨r100,r101⟩,⟨r102,r103⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def ziY:=tree85 d (rL8 [qSl,qx3,xlf,zvt,zB7,zCr,qc0,qdb,zXP,zWr,zRi,zZq,zFi] qSl).get (rL8 [(s 5 10 5),(uFS),(uAW),((fun t=>jU (t%268435456) (t >>> 28))),(uWp),(uA2),(uQQ),(uNi),(uE3),(uBo),(uJB),(uDr),(uHp),(uAt),(uB),(uOF),(uG1),(uS8),(uCu),(uCm),(s 4 13 22),(s 5 9 5),(ua6),(uOP),(uEw),(uGw),(uDv),(uN3),(s 3 11 31),(uNR),(uLD),(uVj),(uCF),(uOT),(uD1),(uBA),(uFB),(uBq),(uAG),(uZu),(uNI),(uSt),(uDQ),(uDs),(uBK),(uHk),(uAf),(uRQ),(s 3 10 25),(uJr),(uX6),(s 3 10 26),(uHj),(uAD),(uTG),(uYV),(uWW),(uWX),(uCH),(uRp),(uNP),(uBB),(uOo),(uEb),(uI7),(uBI),(uAP)] (s 5 10 5)).get (s 5 10 5) 7 4 7
theorem uCjO {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42:ℤ}
 (r0:wdV x32 x10)
 (r1:0<=x33)
 (r2:wk6 x33 x32 x38)
 (r3:wpJ x27 x35)
 (r4:0<=x34)
 (r5:zuX x34 x38 x10 x8)
 (r6:weu x34 x11)
 (r7:we7 x8 x12)
 (r8:woy x2 x3 x13)
 (r9:wwy x27 x41 x14)
 (r10:wjT x5 x15)
 (r11:wjT x6 x16)
 (r12:woy x27 x41 x18)
 (r13:zTw x27 x41 x18)
 (r14:wwQ x15 x19 x20)
 (r15:wwy x2 x3 x21)
 (r16:qna x2 x3 x21)
 (r17:we7 x21 x22)
 (r18:web x21 x22)
 (r19:we7 x15 x23)
 (r20:web x15 x23)
 (r21:we7 x14 x24)
 (r22:web x14 x24)
 (r23:we7 x16 x25)
 (r24:web x16 x25)
 (r25:0<=x8)
 (r26:0<=x29)
 (r27:wik x8 x29 x36 x40)
 (r28:weQ x38 x36 x27)
 (r29:wed x38 x36 x27)
 (r30:0<=x32)
 (r31:wgw x10 x30)
 (r32:wdf x31 x33)
 (r33:0<=x40)
 (r34:0<=x42)
 (r35:who x36 x9 x0)
 (r36:wed x1 x9 x28)
 (r37:0<=x27)
 (r38:wdH x40 x35)
 (r39:0<=x37)
 (r40:0<=x3+x30)
 (r41:whN x36 x27 x8 x2 x11 x1)
 (r42:qbX x5 x30 x8 x2)
 (r43:qvm x5 x30 x8 x2)
 (r44:wlJ x6 x36 x27 x31 x8 x2)
 (r45:wmP x6 x36 x27 x31 x8 x2)
 (r46:wki x4 x36 x27 x3 x8 x2)
 (r47:wk9 x4 x36 x27 x3 x8 x2)
 (r48:wj1 x7 x36 x27 x41 x8 x2)
 (r49:wjW x5 x6)
 (r50:wjW x6 x5)
 (r51:wh8 x5 x6)
 (r52:wfS x4 x7 x6)
 (r53:wfS x7 x4 x6)
 (r54:wfS x6 x4 x7)
 (r55:wh8 x28 x42)
 (r56:wdH x27 x28)
 (r57:wdf x27 x28)
 (r58:wdf x40 x0)
 (r59:zjT x31 x37 x36)
 (r60:zRG x37 x31 x36)
 (r61:wdH x41 x42)
 (r62:wdf x41 x42)
 (r63:zN2 x30 x37 x8 x9 x36 x12)
 (r64:wsp x2 x3 x13)
 (r65:zfY x27 x41 x14)
 (r66:woF x5 x15)
 (r67:woF x6 x16)
 (r68:woF x7 x17)
 (r69:0<=(-8)*x18+x39)
 (r70:xuG x15 x19 x20 x26 x17 x16 x21 x22)
 (r71:qoJ x15 x23 x16 x26 x17 x14 x24)
 (r72:0<=4+17*x30+(-1)*x31+(-20)*x37+2*x8+10*x9+(-3)*x36+6*x12+x41+2*x2)
 (r73:0<=3+9*x30+(-1)*x31+(-10)*x37+(-1)*x8+4*x9+(-1)*x36+6*x12)
 (r74:0<=2*x30+(-1)*x31+(-1)*x37+x9+2*x41+(-1)*x2+x39+4*x26)
 (r75:0<=-1+(-2)*x30+x31+x37+4*x9+(-2)*x36+(-1)*x8+2*x12+(-2)*x41+x2+(-1)*x39+(-4)*x26)
 (r76:woo x34 x11)
 (r77:zhZ x15 x23)
 (r78:wyk x41 x18)
 (r79:xiN x41 x18 x14)
 (r80:bZV x18)
 (r81:Xbf x41 x18 x14)
 (r82:xQB x21 x22 x30 x5)
 (r83:xPW x27 x14 x18)
 (r84:bZa x21)
 (r85:bZV x22)
 (r86:bZV x25)
 (r87:bZa x13)
 (r88:qjE x24 x41 x27)
 : False := by
 exact Gap74.uci (jYu x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42)
  (efAb (l (q XnE)) zgQ (l (o zuZ (q (jV4~zuN~wip)))) (l (o zrk (q qMI))) zMw (l (o zRt (q (xVX~wgH~jVD~jVA)))) (l (q (qoN~wf1))) xIk xWl (l (q (VS8~zZp))) jBW xQt (l (q (VS8~qDO))) (l (q (VXg~wia~qAe))) (l (q jVpD)) (l jVpE) (l jVpF) (l jVpG) (l jVpH) Xgh XjB (l jVpI) (l jVpJ) (l (q VQg)) (l jVpK) woe znY (l (q (jVA~jVw~zy6~wh6))) (l (q (wgH~whF~wxt))) (l (q (wip~wgG~wvm))) zrI (l (q (wfP~jVa))) (l (q (jV1~jV0))) qTK qCw (l (q jVo9)) (l jVhc) zfE (l (q (wh6~whJ))) zD1 (l (q (a (v 3) jVa))) (l (q (a (a (a (a (whF~jVm) (v 8)) (v 2)) jVG) (v 1)))) (l (q jVqI)) (l (q jVqJ)) (l (q (wkI~whF~wxt~jVt~wf8~wmr))) (l (q (wkC~wgG~wvm~jV1~wgA~wtK))) (l (q (a (a (a (a (a (v 4) whF) wxt) jVP) (v 8)) jV7))) (l (q (a (a (a (jVY~wgG~wvm) (v 3)) jVA) jV8))) (l (q (a (a (a (a (a (v 7) whF) jVm) wnS) (v 8)) (v 2)))) zMC zq7 zxJ zu9 (l jOG) zlT (l (o zpl xvN)) jTp Vth FNx (l (q (jV1~zhT~whF))) (l (o zTF (q (jVt~zQu~wgG)))) Vj8 VGs (l (q (a (a (a (a (a (m 15 jVa) FEO) wf8) zy3) zy6) wgF))) xSP (l (q (jVm~wia~zDO))) jiE xF9 VXk (l (q (qDO~wgW))) (l (o (q (jVM~jVh~wlS~jVV)) (q (xEe~jVW~wlj~jVV)))) (l (o (q (FBD~jVc~jVV)) (q (xEe~jVK~woK~jVV)))) (l (q (a (a (a (a (a (a (a (a (a (k 4) (m 17 jVa)) jV1) FEO) wf8) qHV) (m (-3) wgG)) xTo) wia) jV7))) (l (q (a (a (a (a (a (a (a (k 3) (m 9 jVa)) jV1) (m (-10) wfR)) jVA) wwG) whF) xTo))) (l (q (a (a (a (a (a (wsQ~jV1~whr) (v 9)) zrw) jVH) wgW) qpt))) (l (q (a (a (a (jV2~zay~jVt~wfR~wwG~qeE~jVA~wgF~qmx) (v 2)) wjc) qeO))) (l (o (q (xVX~jVG)) (q (wf0~jVJ)))) (l (o (q (qIi~jVR)) (q (jVo~jVU)))) (l (o (q (jMR~jVn)) (q (wia~jVZ)))) (l (o (q (jMR~jVn~jVq)) (q (wia~jVZ~jVK)))) qCf (l (o (q (jMR~jVn~wiI)) (q (wia~jVZ~wiA)))) (l (o (q (a (qfI~jVb~jVy) (v 5))) (q (jVx~jVO~jVa~jVE)))) (l (o (q (qfH~jVK~jVn)) (q (jVX~jVq~jVZ)))) qRh (l FH6) (l Xjg) zjV (l (o (q (qcQ~wnS~jVX)) (q (jVf~wia~jVm)))))
  (d 54 (d 60 (ziY 0x4753031f7d486e6ee1931e5cc709f8be386278e1b085ec31f6f1c387a93f0d807237d8507cfcf93a1ae4823ec00369ca03f48da36b0d1f8249a36c05c3397dc9d0d7241549b003739413b6b6b0cff5647d1f1cc0582faa4546ee21a08c92070aecd353944c40df32fc9de0d75789645a93620092f6a3da280ba49621192e78abe38962789dee4b62104f4c7f5f9667cb261d3810e8e4c906e3c488230b7b366dd1101709e6d3030873331fca7e11f43f9791c0c867815c61f1c8f9b0fa61eb0f9e74fb105e69fbc3d8494d0b8940fd61f4febf2ccf964c3a7021d1c9920dc789104611ebf4d9b744406423d71edefc6723a0663f012919f90f1c401ad8421fcf83f43f47ca61e51410c04da3989cc84c222e39c116188fc3ad006a1b9a88a3fcc9e23af8cde60cd430f447ac3ac466c318c3f14a7f4c667949fe104132c1f03ec55d1fba47278d27a49842688c720611624cc4933da493da90d22c449e105142a1e83f353944dc7d1be3ec3cf6a6576479723f141b1d1d24265c3e36480a1252e1983f4df6fd7ca679490c134705cae11fa090d8e248265d358901685e6a228335393d440c3e7789de0d75789642a93620092e3ea8a02e92588464b9e2a2ec38962789dee4b62104f4d50387f19c8e8199c04a46e43c18c6b608103281203f5d009218871100582efb7ebe533ca48609a39a3f4121b1c4904cba69ae8901581e692701461f68b85a0680e2823f) (ziY 0x1313d454d38cd61351c0d61230ea8038138047003821da07071067051c09c00a88701c4162316901511c1aa0f1062394f40f9f9f27435c9047c11b1ec5c96109b4268da374f8249a3e17a0f083377d3de2f4b8168e918281ea6885954c4d024d306a04a6594ca7109af8c89e5cf6478847fbac8346096645625f1f37f0f078fce3befeaf1f85d3e3beb7e1dfe145e6bef7d8727b823457323728704bee852a6c2f8de90a8af78bd6a574f807a6a95d128bd912895082a1e9a3d39e3274205eabdec2c4943fccf4d8ba7793ef1fbe2319a263c0c6cc7a1d83cc5466a35221ba9181043cd1e73dd1d58f6232052b3cd8490d0d0a00f88c8807a891501857b7f69fd2fcde0d993e1339c373244db7b93a9b81822a16e8db480424802208adea4fb2caf32dc2030804980cf0b20fc09415809801c6a00519040a2dcce09c01e4708348345c4dc8441121102404a10030aa0c311835c0224880aa73a74267ddff9c3845cf7e06f34a20dc4e6fb0ecc306fa1cdd1cdd5ad86e61306ffddf8088b7e587339b8b5906240cc8ba0f855734461fdf3e9fbe4fdf4dfcf1e989f612eee7f872645f4b52e20a79a7e5ff7e0cb8235428c78803908d009e0f82321febfe06074f81cde83118ca1f4a8217890f087031918c20b46543fefcfe470f808e55f0818804940ce8a60ffeb2f80c0747c0733d031c450fa2a0427890f087188e20413462a25f5f3948707c23157c1028804980ce8a80fcfb2fdbf92a5c0a6b410ad520f3493016eb158558e8bfb73b8a40a7d0a904140cc8840f8e6f8b81f18cd8b8308830c5840340f8fedf317253015158057e82600326fb25557461fb265892605381027e068f562491b066c28d77ec49811628d8646bbedfd828784f404b2794f3423c33c0b25cb9f504718d85817d24613ce733c1707cf17e7a3f1c39c3627df3e3c78174c7a1f27f39f90f832e73d87c678f985f121e543c278260e79a78440a98ecf9447b0934d85a6395e4c8d3c44053e950e8a92888808aca1fa022ba020909f85e5fc629f672791c9be92013df0381df0ca87e4a2439c81646442b4a8fa8145f72c7b4a6383512f8925b8c7cfea6f9240137c0733d03150fa2893a02c46220ad151d405177163ce22f99a44b84980cd0960f88c8807a891501857834709898c12a00e04e011c00e082681c1c419c147027002a21c0710588c9640544706a83c4189053b717e87c3100be45f48a609aa446289832614d49b3ca2fc71764ad3586c4f904c1823c0310212260244bab1c0c96645625f1f27f2f079f9c77dfd5e3f0ba7c77d6fe77f8e5179afbdf61c91f4160fce596495065c4811f811b6d48b048d06c8dd38b82747e1710f2c20d34dd27215c3f2e6fcb919cb283e52c237e8c6108a3021e5e9e69e8ee6e7e61c8fee8334c82203211a8a08c52070ae69243486b7312d05a070aea2a0508038ee59)) (d 78 qx3 (d 81 zB7 (d 51 (ziY 0x4d033c31374735023e7cb0f3d8975a3b96dd0deedd07a5df5c9d59fb24e056dfcfc46704a7a2609aee740af39bc7b050249abcaf14e9f5899e5e7ab85072d7bcf2873a20aea83b2861a6298499bb6e6f58a6a9fa7820090c0640fb546020ff07e8dcb047c17cf164c7ade608796eb8f5068c81343c87841a14e5f6fc7924f43824c090dbcfc467052782609aee740af39bc7b050249abcaf16e9ed899e5e7ab85072d7821fe0fd1b817221f0be07ec7ade0688796e64c166b21343c8791a5b97ec7924f4389c040890e8960f89f44603c493c09e7341215d398a0389068ae95d51e9f8bdab890384d4b0760f8f87ca6794934c8392630511422051cb3824ba69e50056d3d8534602109c3aa071b80380e46a073882a2ab0e41f625890e0710ec2138c39aa7880e270082cfb55e910fbf1f0c6fc46e28878110c0886887bb1e04ddc328659433bf38b818486028b44ddd26ee932ae172443f0886c91369bb84c90d0cb9e9befd4c6cdbc341a59430e18532a6361b468ec289b1c3587bce4df9a6a6f0d880c7824270ea81c6e00e66a073882a2a80ea3907d89624381c43b08ce32a7880e27007cc3895e5752363f11c5378136c89da016387365cd835270348614d163a58e9547a6fc52dac70a9096bf9b6c70225c52f0fcfde39f677cfd337bedf707ee5dfc68f2955e7ef393e068bbbfa8c1b47ce19fa355e48a303d8903e5108d54562099faf89f28dd1055074b78225c43fa5e0fc7ef5cbb2de7f27c74cdb7cdf703f7768f24a979ede723e074b3bf3dfa7c2f1f75974cb3c7c94e0f3f03538f4b89801217793e9f3e384d0076afc6095a979e3df8e1cff831be77466f7dbcff1ebdfa685ca15e7efbc06aabc9692f1e6fc3a3f8186f6eae46dbd6f7e1efefc21a0af7bd78064a7d8533c47022df987dfe1361e7086122571f098766fd6f25068a0a6e46ccc39a627dd7d0de1bcccfd7c2784c687d0fa07dc0b0a3d07cfcf9343c3d423e1c9d40f85b9c231a387894a269c0569fdf1e9a3cf50a2d30e9d427ce118cf9f5a3d1f189c0529bc63109faf1eff6a820fe5c5414bc7cba01ae3482a5211b35a6b5818bee6ea3f63e3f3008497d2c49f979bfcd48207f170a93c3ea8035b2a240a4a2131ac9acb018ff7279ece3e98020a4f4c7507efbfd331fe4c19f32e3cd0a746809f972a6042102dec193266e006a8fff47f0cfc4c0cbd0c5ccc849c8c819c5460208404fd5ccccd7d4006a8be8d67273e5269e5249548ccd2a924911a6331c0611c29e9349bbac006e879b28243) (ziY 0x16134f11d40beff7d352045ea85462353aa23e2374d9204840b7178a54c1b201a42e0856769a3cf509f0e3cfb49d27c7e918c79f1c52aa9342301741ec478c84d3540eb726834f8c6f1e5fc67bb836e08b67ef4893bc5e3f74681349e2aa4d1422c0ef1909a6a81d6e4d069f18de3cbfaf3b836e08b67ef4893bc5e3f74681349e2aa4d142240e0cddf4f4f86fa29a62a7a29cd1f09cd061d098d4d4d54461e61c619fb1b46f06fc629a323e9e61db026bfec477e7f7ec702c0a2efaed3b36602ae29ea9e77483b947745c9427dd2aefb30cddbb2efba07f71e26befdf9fdfb1c0b028bbebb4ecd980ab8a7aa79dd1d3947745c9427dd2aefb30cddbb2efba07f71e263ef4cc4779b9c7cc4d1e625108884d405365248bc0a4620314c94c980c9789ccdb68c01fbdeb34b32047d88f47b151411ea0533e24ea228c427ca691d181a282bb88f98f55c302125e6b14750634669a7c343eb0cfd00119e8f21a3e27c8f3e46f9184678fc78b2a2f3e1cb5e7e79fa8e1fc3eb4cb939c579fd13a4671ec63f5ed5a0044176c8fa8ed801dacf1d418d19a69f0d0fac33f400467a3c468f89f23cf91be46119e3f1e2ca8bcf872d79f9e7ea387f0fad32e4e715e7f44919c7b18fd7b56801105db23ea3b60074b3bc02461cfcc3f445c3679bf9bc6f7db924b7a4bc7a72bbda0e15d31d24b9f0fa9f024b092eec3e9bfdc18de061e1179be3f4059c8ce8ca0f8e7e61fa22e1b1e6fe6f46dc9259eaef1e9caef68384ba63a4973e1f53e0496125aec3eb9bfa0c8c3c22e9be3f40b6f3c657e2bfcb901a62be1582b72a3e8c6dd11da20f6282ba91d9f45313d07a0188afe457f2b015f4e5261059c0cd0b00f95f8aff2e40698af8568e547d1907a23b441ec5057523b3e8a627a0f403115fe8afb15f4e5261059cd0c0a80fc61c7e706760034080177a5c5c92bc32e011b4259f36d032c7830c4cd06e0ff1f9c19d81e0400bbe2e2e495e197008da12cfdb3b2c7830c4cc0680f8331024635be7b8de8ea7040bb68fc68e1a391ac214a44af88b122c34725744454856d44ae9e90f4c9e901f407d3d6cda3f8c00e8e677db856c3d23e9806a8d0f0f20fc3f3e2fa5060b5b8be08bb422192f3bde8343793710c97655e754c0a7aa601803190f7f17c455522eec8a6253c0b4a3b74618f4f8bf5db0a79a2f845822c8622060ae9c74aae9d746ba08b33402b922fd474a7a20500286c7345fc8b3f11c5f87a10c0efdde9f17f5f0859268bf08b98ba206867272a559c81865488d7606199cc0aea4a954a953fc9ebb9fa2ff7de72a50ff10628d0c8ca0fdadcf00918fe7efa5306edbc68691929961c34a7b499b0d61ad0375abe6dfb4d4de18d1370203aefe7efa5306edbc699929961c34a6357499b0d61ad0375abe7edf94de18d13701fa2f19fa7b7d22c6e7b81a0690e4688c34f46aee069a80da53d53d529ef9eec69a2dd3c5242239e7e9edf48b1b9ee0698e4688c34f4681a9b81a6a03694f54f54a7be7fbb22dd3c52421b8f18fd3cdf499845dee0681a4391a2538882f346aee069a80da5e6af3cef9eec69a66ef3612634302603e3f4f37d2661177b81a6391a2538882f34681a9b81a6a036979abcf3be7fbb266ef362204f6aa45)))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,⟨r6,r7⟩⟩,⟨r8,⟨r9,r10⟩⟩⟩⟩,⟨⟨⟨r11,r12⟩,⟨r13,⟨r14,r15⟩⟩⟩,⟨⟨r16,⟨r17,r18⟩⟩,⟨r19,⟨r20,r21⟩⟩⟩⟩⟩,⟨⟨⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩,⟨⟨r27,⟨r28,r29⟩⟩,⟨r30,⟨r31,r32⟩⟩⟩⟩,⟨⟨⟨r33,r34⟩,⟨r35,⟨r36,r37⟩⟩⟩,⟨⟨r38,⟨r39,r40⟩⟩,⟨r41,⟨r42,r43⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r44,r45⟩,⟨r46,⟨r47,r48⟩⟩⟩,⟨⟨r49,⟨r50,r51⟩⟩,⟨r52,⟨r53,r54⟩⟩⟩⟩,⟨⟨⟨r55,r56⟩,⟨r57,⟨r58,r59⟩⟩⟩,⟨⟨r60,⟨r61,r62⟩⟩,⟨r63,⟨r64,r65⟩⟩⟩⟩⟩,⟨⟨⟨⟨r66,r67⟩,⟨r68,⟨r69,r70⟩⟩⟩,⟨⟨r71,⟨r72,r73⟩⟩,⟨r74,⟨r75,r76⟩⟩⟩⟩,⟨⟨⟨r77,⟨r78,r79⟩⟩,⟨r80,⟨r81,r82⟩⟩⟩,⟨⟨r83,⟨r84,r85⟩⟩,⟨r86,⟨r87,r88⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def FBt : RArray Formula := (b 76 (b 38 (b 19 (b 9 (b 4 (b 2 jV4e (b 3 zMw (l (q (wf0~zrU~wrs))))) (b 6 (b 5 (l (o zRt (q (whp~znR~ws0)))) (l (q (whr~jVB)))) (b 7 (l (q (whr~wrs~jV4))) (b 8 (l (o (q (wfR~jVD)) (q (wfR~ws0~jV0)))) qg9)))) (b 14 (b 11 (b 10 (l (q (a (wgH~ws0~jVB) (v 8)))) (l (o xpK (q (wip~wrs~jVD~jVA))))) (b 12 (l (q (jHS~wuu))) (b 13 (l (q (wh7~wgW~qkn))) (l (q (wh9~wgW~zrU~jVA~jVa)))))) (b 16 (b 15 (l (o (q (a (a (k 3) wjc) qYi)) (q (a (a (a (a (k 2) wjc) znR) (v 8)) jVy)))) (l (q (wh7~wh6~jVA)))) (b 17 (l (q (wh6~wjc))) (b 18 (l (o (q (a (a (k 3) wkY) (v 8))) (q (wkY~wgW)))) (l (o (q (wnS~wxo~jVH)) (q (wnS~jVw~jVP))))))))) (b 28 (b 23 (b 21 (b 20 (l (q (a (a whZ (v 0)) wmg))) (l (o (q (a (wjH~wlk) (m (-4) wpx))) (q (wjH~jVj~wmY))))) (b 22 (l (o zpl (q XhX))) (l VBU))) (b 25 (b 24 (l (q (a (wgG~ws0~jVB) (v 8)))) (l (o qyr (q (whF~wrs~jVD~jVA))))) (b 26 (l (q (qUx~wf1))) (b 27 xIk xrT)))) (b 33 (b 30 (b 29 xWl (l (q (jVu~wzC~zZp)))) (b 31 jBW (b 32 xQt (l jVhB)))) (b 35 (b 34 (l (q (jVu~wzC~qDO))) (l (q (a (a (a (k 7) jVz) wrv) qAe)))) (b 36 (l (q jVpD)) (b 37 (l jVpE) (l jVpF))))))) (b 57 (b 47 (b 42 (b 40 (b 39 (l jVpG) (l jVpH)) (b 41 Xgh XjB)) (b 44 (b 43 (l jVpI) (l jVpJ)) (b 45 (l (q VQg)) (b 46 (l jVpK) woe)))) (b 52 (b 49 (b 48 (l (q qon)) (l (q (a (a (a (v 8) jVa) qfh) zpY)))) (b 50 (l (q (jVA~jVy~que~wzm))) (b 51 (l (q (wrs~wpz~wt1))) (l (q (ws0~woz~wsb)))))) (b 54 (b 53 zgQ (l (q (jV4~qTq)))) (b 55 (l (q (qLw~jVt))) (b 56 (l (q (FM4~wf0))) XmH))))) (b 66 (b 61 (b 59 (b 58 (l (q (a (k 1) zpY))) FOh) (b 60 (l (q (woz~wgb~jVj))) (l (q (qgP~wuL))))) (b 63 (b 62 (l (o (q (wrs~jV4~jVD)) (q (jV2~wrs~jV4~jVA~jV8)))) (l (q (a (a (a (k 1) whr) (v 8)) jV7)))) (b 64 (l (q (a (jV48~jVV) (v 1)))) (b 65 (l (q (wok~wh6))) (l (q (VRw~wmg))))))) (b 71 (b 68 (b 67 (l (o jeR (q (wtB~wia)))) (l (o jeR (q (FCx~whZ))))) (b 69 zoO (b 70 (l (q (wzm~wpe))) VFv))) (b 73 (b 72 jpd (l (q (qHn~jVt)))) (b 74 (l (q (wlk~wmr))) (b 75 (l (q (a (jV48~jVG) (v 1)))) (l (q jV4f))))))))) (b 114 (b 95 (b 85 (b 80 (b 78 (b 77 (l (q jV4g)) (l (q (wkI~wpz~wt1~jV3~wf8~wmr)))) (b 79 (l (q (wkC~woz~wsb~jV5~wgA~wtK))) (l (q (a (a (a (a (a (v 4) wpz) wt1) jVP) (v 8)) jV7))))) (b 82 (b 81 (l (q (a (a (a (jVY~woz~wsb) (v 3)) jVA) jV8))) (l (q (a (a (a (a (a (v 7) wpz) jVz) wzC) (v 8)) (v 2))))) (b 83 (l (q (jVF~woz~jVu~wrv~jVA~jVH))) (b 84 zMC zq7)))) (b 90 (b 87 (b 86 zxJ zu9) (b 88 zlT (b 89 (l (o zsT (q wxo))) (l jVon)))) (b 92 (b 91 (l (q (jVz~jVd))) (l (q (wzm~jVj)))) (b 93 (l (q (a zpY (v 0)))) (b 94 (l (q (jV5~xgT~wpz))) (l (o jeR (q (jV3~juo~woz))))))))) (b 104 (b 99 (b 97 (b 96 (l (q (wrv~wxo))) (l (q (wzC~wpx)))) (b 98 (l (q (a (a (a (a (a (a (k 50) (m 15 jVt)) (m (-20) wps)) wf8) zy3) que) wgF))) xSP)) (b 101 (b 100 (l (q (jVz~wrv~zDO))) jiE) (b 102 xF9 (b 103 VXk (l (q (qDO~wkz))))))) (b 109 (b 106 (b 105 (l jV4h) (l (o jV4i (q Xn3)))) (b 107 (l (o jV4j (q Xn3))) (b 108 (l (q (a (a (a (a (a (a (a (a (a (k 56) (m 17 jVt)) jV5) (m (-20) wps)) wf8) qHV) (m (-3) woz)) xTo) wrv) jV7))) (l (q (a (a (a (a (a (a (a (k 31) (m 9 jVt)) jV5) (m (-10) wps)) jVA) wwG) wpz) xTo)))))) (b 111 (b 110 (l (q (a (a (a (a (a (a (a (a (k 23) (m 7 jVt)) jV5) (m (-7) wps)) (v 8)) qpI) wpz) wgF) (v 2)))) (l (q (a (a (a (a (a (a (a (a (k 6) zd3) jV5) wtB) (v 9)) xiT) jVH) wkz) quT)))) (b 112 (l (q (a (a (a (a (a (a (a (a (k 59) (m 17 jVt)) xrA) (m (-16) wps)) jVA) qHV) (m (-5) woz)) (m 12 jVI)) jV7))) (b 113 (l (q (a (a (a (wtS~zib~jV3~wps~wwG~qfh~jVA~wgF~jl7) (v 2)) woj) qMU))) jb4)))))) (b 133 (b 123 (b 118 (b 116 (b 115 (l (o (q (qf9~wzC~jVn)) (q (jVz~wrv~jVZ)))) (l (o (q (jV2~wip~jVV)) (q (wgH~jVs))))) (b 117 (l (o (q (zHs~jVI~wpz)) (q (jVB~jVN~woz)))) (l jOD))) (b 120 (b 119 (l (o (q (xPK~wzC~jVn~qNg~jVp)) (q (zUP~wrv~jVZ~qpT~jVf)))) xRG) (b 121 (l (o (q (jV2~wzC~jVn)) (q (wrv~jVZ)))) (b 122 zRY (l (o (q (jV2~wps~wpx~jV4)) (q (wtB~wxo~jV0)))))))) (b 128 (b 125 (b 124 (l (o (q (qkQ~jV9)) (q (jVr~jVv)))) xr7) (b 126 (l FHL) (b 127 (l (o (q (jVz~wrv~qAe)) (q (qf9~wzC~qDO)))) xGA))) (b 130 (b 129 (l (o (q (zM5~jVx~jVO)) (q (jVk~jVW~jVb)))) (l (o (q (xtM~wgh)) (q (wgG~wf1))))) (b 131 (l (o (q (qin~wgg)) (q (jV0~wfP)))) (b 132 (l jVhG) qqa))))) (b 142 (b 137 (b 135 (b 134 (l jV4m) (l (o (q (a (a (a (a zPx (v 3)) Vqn) wrk) wlj)) (q (a (a (a zG0 (m (-6) jVL)) wlH) woi))))) (b 136 (l jV4n) jVkO)) (b 139 (b 138 (l jV4l) (l VRp)) (b 140 (l VL7) (b 141 (l (o (q VkD) (q FVV))) zh9)))) (b 147 (b 144 (b 143 (l jV4k) (l jVpL)) (b 145 jVhJ (b 146 (l (o (q (jVo~wmX)) (q (qIi~wk7)))) (l (o (q (FiV~wgh)) (q (Vp0~wf1))))))) (b 149 (b 148 xIz (l (o (q (a (k 13) jVy)) (q (zY3~jVa))))) (b 150 (l XfZ) (b 151 (l (o (q (a (qdh~jVU~qrj~jV9) (v 6))) (q (jVM~jVR~zPt~jVv~jVQ)))) (l (o (q (a (a (a (a (a (a (a (jV2~wkY) (v 8)) zpa) zkd) zuz) (v 5)) zJb) jV1)) (q (wh6~jVA~zxP~zim~zky~jVE~zAd~jVt))))))))))))
private def xlM:=tree85 d (fun i=>[zFp,qmc,zZR,qKk,qqw,qhz].getD i zFp) (rL8 [(uBd),(uGT),(uLt),(uD7),(uNF),(uGD),(uBp),(uCM),(uC1),(uCc),(uIh),(uQT),(uFj),(uBj),(uDu),(uD3),(uaI),(uV9),((fun t=>jU (t%268435456) (t >>> 28))),(uAn),(uHO)] (uBd)).get (uBd) 7 3 5
private theorem uCoP {c:Context} (h:known c (follow FBt.get 67 false)) : False :=
 Gap74.udq (xlM 0x5355767877697526795abd19c21e415f8ab815d1b60d730afc457e2ae383057a083efae9d70eb835c689770a12b845aa4ced7862114c0bd2ff8dfc9b6366fad86c8c8b371b37d37d6c3e91b91a9e7f7512c0600c3542a0514be8d34d89b6d626d3f51e3c0aff1a7bd17e1079057f157a7c60c39862f1107d6660afa08ef7c3a70e1c383be353ddc6c257815e014f497ed786a514c0cb2e7f2ff1d8fcb9ba958f64725f743c8ece7fe5054140565858288fd1dc9c1cddae204fc5a9f0d22a2cabe7531d91bc5a06a0c0c3249da23230c767c34d87686f8489a45334830e7fb087f1fd43f4f9346c3d42460cad415e3face00122467ead227226373f20e2252e1ccbf61f1f9346c7a848c195a827463face002447cfaf493963c830894b86b2e9eeae2a2caea3e7531d8dbc9a06a0c0c3249da23230c767c34d87686f8489a45334830e7fb087f1e3e7531d8dbc9a93030c921685a3688c8c31d9f0d361d99be92368d4cd20c39fec22143f51f81f9bfc36f1327883b2b0900fdc7ee4e3030a26bf57303017a341bcfc0878fe7cbf8b0f29eda239a490d823fcb11244a39f474904d63892183bd80fc3fcd8f96cbdf35e18d560c813463fe5c60c527760cdb1e0864dfd47e0fdbf9331bf264e21c8dd1bca362807dc7dd398302e21ebf5660c0be363821fb3f67e1f87f1b1f2c9e43b562419871ff2e24491a4eec182f4d8e448668e98b740aab29ef020598c0d68fc49a06dac1305cff58697e848a2b9aebc3237e4ea27e1f48ff041238191f243d06462e7da6a0804d1a7dc7c913889d570dd7ff427e02022658068e12340682eec4c501004dcf9f2111212557c3457212791d7131d50341deaa8aa728ef023f224c61dc7af06d84aba44e10548823015f811fa7986bc36474f1d4c59102ed50393ca939477811f912630ee27ef06d84aba44e10548823015f811fa7986bc37472783154c59102ed5040fcab485653ce240b3181ad1f89340db58260b9feb0cefc8e48a2b9aebc343713ca3ce1c18fd88a8c3471fb83b618230667f86197ca75e0c8a27cc3af0e8bcb393a34ba967c56247caa21a08f2882247b02d2388f289b4118fe501af6b1b4ad3ac2b454d1faba222cfbc4c2711f8acd510d08f2882251ad81691c8f289b4118fe5035ed63695a758568a935e8e8922ff1207fa8d7f13c48fca710691c2382327e20a24711faf8238fd280e9d9e344a89cf09e8e4dafc4758e64446bfbc5317ec11f88fc4f34e20d238470464fc41448e8fd7c11c7e941d3b3c6895139e13d1ca4758e6445afef1343d25212791d7131d50341c251) h (by decide +kernel)
private theorem uCoQ {c:Context} (h:known c (follow (follow FBt.get 67 true) 120 false)) : False :=
 Gap74.udq qKk h (by decide +kernel)
private def zbw:=tree85 d (rL8 [zsd,qLm,qQ1,quc,xiP,qHf,jJU,xxa,xEN,qwF,quA,xKI,xGB,jIz,jli,xEt,xAx,jaZ,xL6,qhz,jHK,zZR,jsU,xFr,zFp,qIO,xzq,qZV,jHI,xvV] zsd).get (rL8 [(uB),(uQM),((fun t=>jU (t%268435456) (t >>> 28))),(uQi),(uUF),(uWZ),(uPA),(uLA),(uAZ),(uAM),(uCZ),(uG5),(uJc),(uAW),(uOM),(uZ8),(uIM),(uEa),(uMw),(uEY),(uD8),(uJu),(uTT),(uN5),(uWK),(uDH),(uDZ),(uBs),(uBD),(uCL),(uIT),(uGU),(uMU),(uFd),(uF0),(uTu),(uB2),(uGz),(uB1),(uBY),(uJm),(uNy),(uNJ),(uEV),(uYg),(uVw),(uUP),(uIs),(uAT),(uHB),(uHI),(uB3),(uFE),(uRd),(uTt),(uZ9),(uOH),(uBu),(uV7),(uIz),(uG6),(uNY),(uAH),(uD7),(uGs),(uQa),(uI8),(uE7),(uLS),(uDV),(uLk),(uQo),(uTX),(uTY),(uW5),(uO0),(uCa),(uFM),(uXT),(uFj),(uEU),(uEI),(uD3),(uYY),(uVu),(uET),(uP9),(uGF),(uHa),(uCK),(uSS),(uBF),(uLn),(uDD),(uGk),(uLs),(uMv),(uRS),(uDT),(uBE),(uC9),(uQY),(uD2),(uCM),(uCc),(uGQ),(uNw),(uJd),(uMR),(uS1),(uBR),(uE5),(uO4),(uVV),(uVr),(uOZ),(uBS),(uE6),(uBC),(uBy),(uEN),(uTA),(uWN),(uXQ),(uDi),(uAq),(uQJ),(uBt),(s 7 11 7),(uA2),(uCH),(uMg),(uGM),(uLJ),(uam),(uDA),(uaR),(uHr),(uMT),(uCE),(uNI),(uT4),(uFG),(uEQ),(uFN),(s 5 15 23),(uVX),(uGO),(uIR),(uPB),(uHY),(uN7),(uED),(uTj),(uCN),(uCl),(uAb),(uOm),(uSw),(s 5 11 14),(uRj),(uBn),(uJx),(uaN),(uSy),(uWO)] (uB)).get (uB) 8 5 8
private theorem uCoR {c:Context} (h:known c (follow (follow (follow FBt.get 67 true) 120 true) 83 false)) : False :=
 Gap74.udq (d 113 (d 24 (uB 0x55d0098) (d 20 (d 105 (d 14 (d 4 (zbw 0x44e8550a857efcdf927f0ff97ec79d59083f8f89ffbbc3fb41f2f09e241f754fca1f43ff8993f437f20f8784f09e2799f1e4c5c06eee2fe2ff53e1765f95da3e9062f68c51f690bd1e62992f02c6f46bccddd705cd709c27283898a62993d0e10e53116417dfc2fea7c2ecbf2b91671f48317a3b5ed217a3cc5325e058de8d799a47e7ae8b84e13941c4c5314c9e870872988b40bd5c3f67d3f03ce87ce7e9d2395caf33cd7588f8e1088c2f27e2328a02e1f9fa9f07d84109e8260c2344228817157f7fb19a7c4ecbe920f32623147731183d9e49896906c27741a7d3ce9b4790b020ac969f90b989807ddd67e29fea2f853b29f953b443ae6853d9f62bcf64a14f4788144129e54f45e796b67058a9c14e6a708b845c9d3c440a205104fed876c5162378272cfc29fd45f0a7653f2a72299c43ae6853d1d79ec9429e8f10288253ca9e8bcf2d68fbefc162a7453845c22e4e9e22051028827f6c3b628b11c41381070f85e14f86c006263a8208dc483205d5caa7d91c239fa3c467f32af8ae6e2f1574313a3808095e2e352d011110895e9e3447110898080fe811380f9fe4708e4fe0f9cfc9d57c5725e53cabac43e38425782f352c441198651f9fa23823046c21fc448388d0f8aa05c7f9f836f1365ec913bf34e0c5d1c094449c88e03d2d3d3cd0c3c3cd410553c56044201e17) (zbw 0x15caa9ff4fe13b27e53a8119e55527f2b39c633fa4e2c50f542788a4ee3286505844fd3d3a2904fc27f3e9c5384f11605393fe9fc2764fca750233caaa4fe56731799fd2716287aa13c452771943282c227e9e9d14827e13f9f4e29c2788b229c44aa3d2f059030b104a45050d38424042445c0d047773d9f0fa15c5fbff000342f9b647a159b999d9b866f26a94926853b6294c142fcfb5726826926a26e7611304fbf1fd008141a110e8e3aa297f62fa3b50ff13a17e6e773b82d06f34798bed1e047221d93ca35138d81462bf62ca90e2c8bf247a7dc0a7f1699460a3251a28d9c672360978947a40e2637f027c3f4a0712c4f2921a919364e75361c412bcc8e66609f75239c2a1be05122924acc26332999ea22b08f3c16136f83c9f8f7e5ace2c794914c68cb763110af936707d929b9efcf452570c72d9d10511a231380b981f83e1feefe2c3ca7e2c0c6c93a6c4df913382b79138a0f9e8a08ab86396ce2c8308d0f89205e0220a13438c0b0de790d1e7d2fc4b2794994a0c911e37664edd8719d3ee5260e170e9cca6e14ae29f3d2411488cee171b95d9ea20e534462f8174aa4e998241a11108e1ffaefff337f39f0fc98327fd7e7fd90e082a70cfc30cdb902649c2fe9055da1e4cf9de8ffce8c9cb03c0f1e401024110670c8ca21d2c49d51413edbe79e8c9f89f7c93739247da8d34427b942d33d742c38885b4f0a38c6c421d1e723fd314ce16fcc9209241a0d1f0884c2a166a909312261c80bc619f07fbbfcff3fa6e6cfd7423d3d336fea7aefe5a057e96df05e790cbe9a93f93ef74e0408ff1e7d7b3234550ff1a597c13e3d1e7d4fa9f8964f29219b19234d95fb361c4157993999874ea4e793d37df48045eb3098cca6cf510729a221780bd809c57d5fc44123563d58f2488045262617e3924a2217039114906a05d0970be7bd1cfd3efa4980a7a91e550b10be1b66be1836f8582e0209e2582984a7c9f984b0be060e16198883949100b605ce99333d7dff1285e6b23949c65cbfd97022da792a7d0c09427b175031217cfa9c08132504a49512f71383bc594002204e0161bc7f1fdf898723d1f687bb161e0be5e7dc4f27c80220ec2c0ce2a730f8a9fcfcbcdd4e4c4c2a9fb539f748b5a3d073c4bbaf1c43ae25c2b08644834e712dc2a84183894f0f5be365318caa7f241f190e4651fc701040823ce250e254e258e25cc2021aa244a4c0177c1f87c1f5c8e693e4865f904d99f64cf667c44129c9e97082723cf4a6dbedc8fe0823c9c2749e27cd907192251680b95fca8451f141893e4f84050ab090680ba85fd45043753ea7f5487d4912049e1aea55028094805605ddc3f87fa60ec7e5d97da22b9b12f6ae1c7d1c4b090cf818a223c5777073701013c0a1c2c672322585f1517e17f3c468be564538f4109a37b5f6de12346988ca24b650e0896e1523e7ad1e9308834625167c88394d100ae05de4f422344ba854f4583b9f1bf8bfef89d17e6ed1f4303eb5b89891c8ce61321a9f61110f0cefd6ef70b9fd0fa0804121119cce4520aef8dfc2ff7c4e8bf37259c7d0c0fad6e26633984c86a7d84443c33bf5a47e7dd3e87d040209088ce67229057c897eadf8788697896cc90c138ee24fc05041004b49c8e584e8b10a829ade2f27963691e0280a53a7d91150278d3d23c0c2a4911141434ec011111703411ddc3f87fa60ec7e5d97d158f6b147ba1e8f8584867c0c7d11e2bbb839b808092b8c2c2c672322483f793d088d139fb70f61fcf98ce8475201fe7134521617c414207e83f221a34b267c8ffbcbd3c0c0ce0a0a19c47212434402b8170a5f)) (d 21 xKI (d 17 (uJu 0x3fe1783b933c1f9762fa13891c71fdb0f213949b2d491eb0b2261fcf743b8b0b2948b2d22125751) (uQi 0x3feb86c669f13b2fa9841c7faac1e413792b26a41bf58907abf4f3a6c160b2790b2696054ae51)))) (zbw 0xe0a8443f8f0993e1e50553448be39e53836b4c525e16c412d9f7d44c6195a228892aba20a23442240171fe1f07e4de0f960d49d0989b8e3e59d0ed3a69549b0d6872083f7da1f8e1ca7452a4042bb10719a211480bad110a98ba8ff4fcf178e6c7eb872e27947a332e848a34484fd79d564ec797eb72279c58b44f11224662744b18f1f9e178e6c3f5c3a11e09e51e8ccba1227c2f11213f5e75593b4afc6e9c9b8b163d12246613a124244029817757f3f3cb8cd9f5865cfc4ce8cfac7d1d1d549f1c81e8538e19db2d31451f557e88802fd5fb09c0b3888090ae84f48068ee22640681ba10c494a1919a049fadf1c485042424e4a5fd044b16e0f)) (d 85 (d 66 (zbw 0x690a8fd9070af949e6f13606c8f1435347de26cd48376d4d29fb53c8020a412de472646d15f1042096a73e804541ae7da2e1ac6f2d0691c8a364737969d0364f53ed96cc8a1171168de8e926a341161169273e452258df771f86ff5e70dd9bf2dc9e998ded4c5f7b843793ed7dbc971bc0f230060035abebc9b83736e1e43cadde08a635cfc0dfd3ce13b940f0df96e46d8998be68e7dee10de4f5afaf9abe6de079425714fe5e4dd13b8f21e56ef045619e07) (d 18 (d 104 (uBD 0x2bf9b70e88ea578559074838fd9072dbd36c564f8ef7e099dd80db3f8fe1495caf47740db06dd8ee1f61) (uCL 0x2bf9b707443ad702a0557697807ec8396dc953c40ac9f07e7e099d6c1b45f8bf052d5c7e550e86d0dab07c3b61)) (d 133 (uAW 0x8ba809c389c) (d 135 quA (d 105 (d 127 (jU 7412373 0x7f3f7f6f0f770f8803a63aab98193c34367e1983a1d1) (d 142 qwF (d 17 (jU 8395300 0xbf8e3f77f0fedf0379bc8db1700711422173cdf4a41bc70c0e60c018437488cdc37c5a4be5bd3fe1b8361bc37b0c2e60c3f9b9) (d 14 (zbw 0x540a85935dddfbbb7b27845fc8ac8bca299da91045884a30b1110694c945945b4599ca4bbd0dc435114114d14e0422ca2d2e2c9afa2ee893a9df4f7b13e09f3dfc4b09e524f204c668d62104aab36994c9e51f9c42890480ee92831a9a5c4a34e4fbbbc7f3e67e2593ca4e6a4098cd1ac420954fa336994c9e529f8710a2412691fcd2e2319f487f890fd3c84fea9e14c7f53141162a63cd31390eab780d1fed72268d0e3080d321263e48e68fd1a3f4f1da3f84e242529885313daad70e59a9a1d40bd1560a9a827f5e7f3f53937b6fad86ca6b70d6d9a6c2623537ad6990ff0eff7f5fda29e6b4494e22997164d583d879fca7cfd2af0b8a59dd1026291776752104aa5329b4cce54b91c4281019a4d21329a5c4731ed64b51d467bbaff1bd53e4d7e05f330391ca0513b5391c9a4322bc006d89e8a29eb42fa2f95a4c4e53500ed2e289878af68c421d477a7fc8efe93d77c9afc17ccc9e90593357aa4864af081364f4b29eb45f4f181c4633520cd2e2615f13f3e83f59f492f80bc6464ea8031772a0844567204393918ca8a7c4be4406110c9514f11cbfc7f533eff6fe329fc5f3e532f4f4532532471db275d0ce24e74d8677e5e1214e8c4c09ce1301309a9d3389933d3d1a8fb3298f29826784cf3c4c49ce1311319ccc9045ddf4ea12bbbcf1a429fac652bc62628678771624f3a1e5448913122204021fc97927874ee49c44a09026474aaf1506b8c7dde78d214fee3f1898a19e1dc589e353a1e544891312220400fde91fc97927872c7cf724e225048137b8ac3fcf51275411f3b3bedfafc54f48a3aa05a514fc752c001618168b99fbf0f2aa6a245808770511a211180b97e4dd2fcfdf7bebcff55bd68e8dae829ad4d4f3726f54c30311b8370a694e1be76f3aba7a87694c3133b8aa5be24ea82ee7999de7ef2f86391d8a8b0a38d4b02a2b3be1c9003208970bcb3c92106f938fd7ddf7e359bcb4f6a40f89d46a82081c7a791ba9c3e5f2794b7cb7a7b48a2d1fdd2e2515f15cefa7c3fce9fcdf32be05b2f11649c0b84346205c77b5754a05cfd18ef0140290b9174ae8ecaf899f9e2d058d75de0288533ab11a4abca20d089be71fbeeefc58f29ed8aaaa4166595b2c4359f27a7a48a4a2970d0a79daa3fb7db7afbf91f85b892e0c06e60a3d85ec0264cac10ecc9f547ca7a6fc50a91e97114a3be2542f8494fbfd1f65b710084e49238a42275f88bd2d24f321130c210446261d0172f835bf8f5f5fb65f3676ae0725d5c6ccc8c8de203b17a413f31725f2be8f6b6a82e971189fbd770be4da5e9fbf70dfb33738eb294a665c66c9bb94d85294c7b7393063c87564b87e4dde8e904cf1ec8c9ca109bb5a12a04ad014049dd5990219457091ba310444446f3f422092f754920d0829cb8fd7d7cdd53cd66f3a4f403f2ea6b0420e2774beb81fa3f4f546f4fd251d4122f9711c939d15ce3b43f687eb9704fe63995f02d5790b23630d1881a1c6d2d52817470418c0500a42e4692ba3b05e64fd21fbe2c6b9821c60288533ab11bc8fc9a104d738fdf5fc978b1e52be2aaa9059a2b6588691cf4f49149452e1a117824a0551f4fdf677f23f0b7125c46d31c147b0bd804c991821d98323d1fa7a7942a47a5c4321f1a955f0931b6ff47d96dc402139248e294afc45e9641213cc844c30841118a07405c7c4ba3f43e8fc73e9cc7c71e0c5850157ca8910f48e3c8a8ac3fd9653c1848a684102f2a72f126ba1f8e44490fbfd162420b60ac8a540fc55a5e0c245281881713f89fc575f3f3fe9b27ccc8e13398a40c7bd2433f48a81484f1313192bbf5a37d3c469349aa4944a7714c2bf47fddfcf7f1b1f2cff890e3d7caf363c0004e1c7a7b43e8f968d19ff00419d888041f1f98fa7cf1fa7e71f8c4c50cf0ee2c4f1a9d0f2a24809091102007ef48fe4bc93c384f363d271128752935c571fed47fd77ff917e7e8b622f945a0fd1e81171275b3478848d744d1e0d1e8d0029376a93af45c8d0cae15700c108be9fff91688b1f93ae5c6b1ee5f) (uTt 0x17ff76ff9fb44f0dd8df96e6bd48b8de2a7f1bfb4c37a7a9f18430a6f2227113a321900b2a2fe4dfa37e5ba3746e089c227aa7c612fc2715c899))))) (zbw 0x1d82a3f67cba9a6e4dbdd1a46c3455ea61737b4490c3f86ffcbf4c5ca64f446530f0dfc71d4faf3d5ec7163cc247012af228f03f1d12c149de3284245825c20a135361d01713bf161fb0e2c3cc247009579143b807e1d0960a499afd210992e10609a9b0f40ba5aa09)))))) (d 14 (d 4 (zbw 0x2382a6909fd7fe3f37c94f0df2d83649b4428fb8b6668366d9442097030fe137497d7f5f6d0df910818ff4a0a07fc44bfebdf8fcc3922f0df96e6bd6e8415c6c4dfdc21bda0a9782f01e239b6ecfca1b22fe4dfa7b7430f20a8784f09e13cb58f26321f72ffd7bfb7d81b1c979e0dfcb79afa899c47bf1b88dfee186fb47bc7585a8da85aa420f1f03e8fc5fe46fe9ede86c70fa0fa51ef16a56a7f3e11c8f7ab1a4eafd73f5f1e7c6367d6193912ed1f586b8e4607fa221798e27ced9698e3ae01f9799061929f1240bff8efefc0dbc4c0cada14cbc4c0c9c1c7ee003f7280b23074727f5f3430707303fd91888c79dfd7fefbfdf6d86d9be767763ed37a6fa37a45837bfb818fcde8fa1868c0d429a5f96fa6f9da6d360d06999fd868c22d9df77089d423ebee17e63da785b2f9595f4d1147b40b91c4220125cb4082e8993bac166b0984cc4422113d0c00522299d7bfb7bf37ed3c2d97caceeda688a3da05c7f70108804972d020ba264afd7d60b3584c2662211089e86002910729aa21740bdff5efc37fbf786ecdf96e6bd5330caea62a7dc21bc8f686d05a4de4cabfa0fbc5e52febedc1b9b707dc3eea07168ad1ffe88c873e1c3f77ee7d43e421d002251632830291eff8228097820c1452a1881753fe6f3ec0cadc69b70dd32e9b15d8d8351e63fd0d2b6192ec2189c74a19) (d 87 (d 121 qQ1 (d 117 (zbw 0x450e763f9a494be5f8f70a1e08bd50a46234ad5113c91ead248c4c52faf527740306c61da1f6a252f97e3dc287812f9429188d2b5444f247ab49231314bebd49dd00c1b187687e4d2a585d773f3f9fc4fe27f93b27e674f4c1376dfcf4c53137cf6738262300c66f843d26f3745cfdf11d2709c1df5386e1b9a64310cced88ca85e5106843d87e13e13e9264f1911990063a8211159c810e4e4632a46f990bb80864a8a787e83ced33efb6f5f7f1e1e82ae424a3a8c0e4795401313d031f990b29b99fa6f47b2153538864fcf4254efe7cff2ce4e4f49ecc686364045313489cd24844fe97edd2c888761052528208175617c24a7dfe4f27893c6cb6e20109c924714844ebf117a5b4844c30841118a07a05ecdf7b9dfcbf8f605e3e25fa2f4e190e6de938fd19ce39a9113626bf4e1763f13420b1840c94c09605df3efd1df87f363e72b916f547b1e01f8f444289e87d1f3a62bd6a1fd2c43b40e3fbbfae70fe0f509872e7c62826cfe0c629e0e2452015817aaa44bd5fc01800c7041800c28e281902e1f) (d 123 qHf (d 21 (zbw 0x58d2905fbbe3dc2878217aa148c4695aa24bd5a49189887afd5a91dd00c1a25d70f53fab1a920bf77c7b850f022f9429188d2b54497ab49231310f5fab523ba018344bae1ea7f3d10fa4010fd9de4d08982021f212847c60f284dd790040cd3374268f2bc8441ef84c207b3baf420676541304c8bc61a2428859c94f8d205ddc43c90021f021e73be2140410c218a1278c0a4c347e18081dd30d22a4060c6a0436775f42033a9520dcc39821422d2778b3d088524d1a874a1f02e877993f02fcfbf93613e664b1f85947180cce4329a107e13d0590b0b9ac7ef7c0ff47184c47bafa0ef043facae22ea6f953bc7982878fd97e7eb617cac08f4738796a53123c54d265311c187f73181cc61e1f8be9e29c6298fe32388aa99c5c00cd538bf51fe2d82f9595f4ab559089e2518dcb20e0b9a800c8fc05f4f2888f52410e047f71644514befe950bc46237dfd1c5e8ba43fb4808c1413d7c8bca8109d0e888838cd8986e05ce7a12978fcafe8cc1f16a08e82b20280f10441018c1d7e01f921179620bc02000150a042068a744e02e5fb8de7dfbf7e6f00c4efb0ca701c2316c23b90c3905902bad407438b309c5620bf27fb0ce320be0e46c1b4dc012504403081752fe5451944207d1ff227ebbfc4d5f0bc5357b0fc7515574114719cac0340f314cb377e2f4f0c0701de0314d077811fcd24c4584ae2a61a33fbf81bf15fd06678462d84674b82a815d66039401781873a6a62fc0ff9186e208c01629e27a4f95391e56b8fd5fe6c1f395c227eaa41680fc1e8221004b4d35f80fa7a22f5a0bc07f4b10811a9c1280bc3053bf17e33fb3f6f2f833e57f835381c465714dea105f627b17c0c4e8e05989c9082bc72fc1beccf7f721a5c008f70ba7cc06348e29df8bf19fd9fb797c19f2bfc1a9c0e232b9fa105f627b17c0c4e8e05989c9082bc72fc1be73f9f704dc8d2e0047b85d3e603224721be47ffd0febfa665fd1914705cd5a3501d181f750307a13138e97f79817c64c5e023118235f10cd14463afe804500e01dfd26943e1ddfcc7eb7f0dbc4d5f0bd8cc54d00dc9c2cb0040cc4fdbe3d1cc0c46e8d09e01fc48c44647f2a29f014f7fc3e67fdf651be5b0187914f1b09872d8763d868121e06386f914e637ec6114e1b1ec740994f0a2a29a16c0bdc00df17ea3fc5adc2e2b2784367f11bd06a91b9681204401182e48fc5cae5011e96823c0cfe92488a08de5578853dfd1c5e8ba43fb4808c14101faf917944f2743a2220e336241b0171c4b5c7eaff1af0e2cae117f06d02b1e4110c10fc8725f8e57202f4d05e01fd9310819a9c1240bf4f8ff0fd5fe1b78995e0de2ae803f72801413335f8f2f1343117a3417803f89188848be1d9fbf9fae3f9f0dfabf9e2f8336f235b233a7714462baf30746c2e27a754262bc65f87fce3374317174478c7f33342e227535c3feaf06de2657845f0ce0dcf8b38313172380fdca115e13cf1f989a182b8574de014e2393fc23d) (zbw 0x164d58348709fd4fecb031cf689f99c2740413f6ebb4fe0a339202133ae9eebb582e3412f38ce46581405275e1d62b44575bebc6a0fa7e164767a854f216d40fd211db4f6dc0774bc645b8370f21c868b5df122841ea1d128f452217e2ff7ff1390457e6e3f2d93826f258c474da7a6c16d181a6631a2ff5cae37225c4dc3989a225acf11fc5fe6ffdfef8fc788345e22cc5fd10790a354867c107a02c104b8e74aa47ce154c61a640a4bfebe2c1798f0660ccaaa1c611911a563c80753f09f0f3ea7e4b2799233632824ed8d3d0848489d3c9dc813b93546f8292325284f0f244e44c57fe0b8f83cbeeefa7e58f328c53211da623f848a3a78ec04b11df47e8ca83c38a20a13542238171a9f1f5f7d3f163cac990734c0328d163f873801fa87a7a2822a6878a10e95bc42389fb3f7f2c9e654049ca016c41454045422d4f2d04ebe289e9f29485b5e1d2af4a61bcc37c7c3c8ca9f8a9f3ea913060153e549549186e38b61601276173c38b55950150dcc885093a7e582e6049d1ec40f90898c4fd524425a0172172849d86c445c21a925464581752f233fa7cfc8ba7d24c4ddd424f4877147d40140f744e7f4938fd0c3ea0bddc91321f209e1ead226aa71e3e767106c00488bb09c5b05d4f8bfc7bf9f8fcb908afc8bf48d3826dc8d4b311d369e9b6c1a6c667717c25c4dc3b16888aa5fdbe7e59d0f282a9905b58279208eda7b6d0cd239e9ea16f06e1d2c43751ff9fa79479e26c5e4cc5061ad02f423eac0ed869f86ce29e4f344f7a1875e1e2879223))))) (d 17 qLm (d 106 (jU 11833890 0x83f6ebfc4d90b8f41f9067d49eb213b5758bdc59b5790660e8c404400404e86149db4a36c86c8320107fb418f4d857f15fcf1021021027369368af9) (jU 11801123 0x107edd7f93645c7a0fd0620cda93c5929d27aa4ea0fb6af41920f8c80900202650e293b6946964a592190c83f7c1939b0afe2bf9e4088110276d2da0afd))))) (zbw 0x54081e67479dbaa79ab02a78c6aa6e30fe7090857bb48fcd92e1be94e99beb61b4f10c7b96c79a1b1eda91d18fc267d2b812a4899bf1a69b266f9289548e0c5d2291fa52445d5de7ec41c187245e1bf2dd5ddbe363bd5483736e50548d3f736f097e0824b98dfe5e4dd0c3882104a0a81aab8571fe12402302e75a07))))) (d 135 quA (d 14 (d 20 (zbw 0x75089a02a7fed3e2f4cbd1f5cfce38fe47e61bebe9a36f5a64dbd31fbc5d7e52e522f4dbc69a6cc7d121b79ffb3fd3f4dcf8fc70e3dc89e51e8ccba1228d1213f5e7429b469f5dc9b913ce4c9e22448cf489831c54ae27a5f1793f5f81f8fac37c1f47ad1f79cb4df0fdf2f9f89225f378cb2d9cf90f9b3b505ea7c2e47b3eb0d47b6b35c70d1da90946f07dfcfc2c44a2f1a840149671e43e6bebc3d2a8fe43154f0b2e413562b92eae2350d911e104e647ff3e3e8688218a67c43a6ae7f1062578165c81c4c573469ae1194c88b8104e32effd1da6040851267620a3343e21817fe4314cf4b2e413562bb2dae21c543644784137e7d3fba7a1a2086299f10511a1f1080babd79f13f28fbf8fc1e4733c0ae30f471beec3ed87a7e1ece70f93cfbe043380f293f987d7894d3da43fd3f4dcd8fd70e5c4f28f4665d091468909faf3a14da32fd6e44f393278891233d2104243a258177a1e955713c75f0a35daa073475c4f062af851aed50419f99cbf9fbb78783b2fa2b1e473fba1e77433e063e4028f0d3d7ccd1d15e7c8487ccdc6b51fe7f268e9b8f3f9c38b9fc4e55a33f5c3ec791dab13ab3cceca6cb23b9748e5ed6812818dc4a65ef447abf6d60ce93cf2fcb368fba2075cb91d788b95b75881ced8a56543cbfdac799e3a8aa5053313193b4895cabe95f8c8868579541552bd6c1a91caf2a9c0158fc8306ba35e6a15aafeb547aa2a932a6ba35d6a1a9bc5763e2a189fbf3725f3c4d8bd4843c7f550720383160c4e90f3c4ffd3cd0de41862721016f10d8bbd95f249aafdf5e418fae2b9566d07de061464cd7982b9f2661b38d9a784152ec2ec27ebab2a3d7973671b3b08c2dc5b61e9f838fca7eee035790d867322fd5a0c4e37022888e770993d866bf49faf30184c86867022390c06de289df6827f1e7f2731f27c989a13c98087a40b6ae6924e33a316e1554808281910ba7e6e666a62752f10117a48a4c1e38b0ba2c111e87fe387e3cf078ffe0f0f14f669113a7c5c31704024f173c188c4783c4ea72e814b63ea7cffe4678b988c4619ba428c4a806202ed23fe3cbf876f89c0e429d077530791fe273583d16411c389c413cbc9e813cfd6faf9d0eae27138cf311452f9ff8fefe3dbe1f079917435d0571f2387fbb0fa0c8338d1688479f97d047c3945f3f5f99d1eba2d168ce11c8ae9bda5fe3c3f86de2606423d077521247f133507408e044578e2e4727caa5f5f343311e204e105024de144353c2a0171ff8fe7f0f67c1f03cc81d0e3aac1f23fead83e81ee895c705c23ea188e2fac0f97d5f31d0f5e0823c1c2803e6f16d7fc94a37) (d 116 zsd (d 142 qwF (d 21 (zbw 0x1d52e114b1a8e4687f1c3f0b0f845c87d08848a43443d400a9570a410ca713407c43843d152b40a2aa7c2614d8989b1043a1ccd421462540320173d469dcf2693fd3f37fcec3f3c3b0fcb013abf26a178c40040f81f913960c7a7f8f2e82f0c8103b840cd4e89605e44aa7f7fdbf9df9fc3367d67f920dc7eb23f9e4c90026382e726d369cfc7d64d9364d385041d88c2fce43fb7cff7cfcfc8fc2dc4a0da6383b0b9fc0264c4c31fb0625a8d3f906655a9c4175e8cc423b0bc053a77f4ffa7737fbf0f63f9f1f8fcb817d0fd5dcfc46f1c4000fc09e07e4be4c0c5d3fe9e85f0e404077141cfa27178440811002310082701ff97e640232a9020016409a4fcff00204381848a442902e5f077df8bed1b03b91addc8a3f58b81c551bd8aa01628de40a010443846c366162e2c21edcee523c0e105013840ee2ebff773f9f7fb6febf8ff0e2e7f38ff9b07f1faf3167c0831372c21179e0bcf27e4cbe7b785e3dc4dbc750a0cec83909510b805dfd26954a23e0b57fedd7f2ffbdc1f53fd3e3ffc4d03551beae88863b8f68736e05b8fc4bdc599fecbf4f8c0737d0b70729c5a5be31f0bd44ffbc9fcf13f71c09acf2267e9ca8108fd7684c538c76082a41496f08e12c138880cde4bca7b24f912798c09993429f01094929676e2167344a3d0173e1bc4da6ff8fbfc6eadfa6e3fde29986551d47b843791ed0da0b44fb9de1bc5958fbc360cfb1e57766dd267168ad15a33ef1194e7f47fddfcf7f1a9f4cff8b02bfca3a160c98f0e254d268c0fe3e5ab369c11326ce5c886fdc7db3f3fcfcfdbf3f0398d5e432b88ce8e370a11c4fb3038fce0c5789c0e2a478a4de66fd3b152092f8c4547df18380280ca8225007be76917919cfd739fab7c14f1fcc6ce7de6399464b89d304ba8d99e68fa1eb989c61f1cf8975a6b7ccf347c4df88c97a38b8f7e44d42f2339fae73f56f829e3f98b9cfdcc7328c9713a609751b33cd1f43d73138c3e39f12eb4d6f99e68f89bf1192f47171efbb8bf0bebb87fa2f1f60c6fc99388f42f5625cd85171221c3ec6af44082a798f0f3131b829d1c4a7aef22fa7ec707cdf1af0e2c9ec15472c08e85024e489c84f9be9e51aa2a088802ff00519a9e11c0bc6af86b9f8f0f0f8afc3abc1e2727d43847fab41e3fd830580c47929a26f3f93c688b584c28844be8e45079ef42f9eccc6707d5e70f62fc72c9ca9c8cf97c3a1f0cdea1264e8e1e7d3927a9ea5101e39b918bf0b7cb20f5e7bf9316e89f1f7a2d465b441d6422146d8b9a5f1fc07cdfc8847907377a6be2e5e35cf89f305ba3851894e8ce05cbd5cfd56fd79cfaadf14e5ce1cece7e79c88c45d23416251cfd3345920f0e712b7900dce090e9624a9adf9d24d0cdc40117a3c6677f95a02bf95f8fafc2cea3f2bc542a4418a804d4032abd494a3320c007e31a194a4464783f552a915025c6228bb7773486ff6ff3bfc9d063745879bf771ba29e5cf04261c7f74d90c86430f28e00361820f109532bdff3e47b81c3ef17014c5d70e227948954fe3d3feefe7bf63c6c7ce63ea06d1fae98f23e2200580f05d1b99fbf27d1f3a69a1709043b8308d1009a05fff77f7efe5fd8f8ec7e798fd606e8febb1623e45e31408b80f82f46f39fbfc3f3d3873e85e19224cec41c6688c5a02e721fdbe7fbe7e7e47e16e24d80dcc1d85cfe013263618fd916a34c7d7c8332ad4e213af466211d85e029d3bfa7fd3b9bfdf87b1fcf98feb817d0fd5dcfc46f1c4000fc09e8be4c0c5c7eff5ff4f4f0720203b89ee7dfe9d1cbf97f02e8bc763f3cc7eb03f4beaec58979178c40032f06e8fd9dfd7f873283e1921208ce2e45272e7f6efcbf190f1b1f398fa81b47d5d144780344404c782e8d94aefd7f0cd4c1251e2138f7f2b1a52e110e4687f1c3f0b0f846c87b08848a0658189a0054ab8520865387f2101f10f0a95a051547e1faf844db17410e8733508bce1cbc8ee7f8fcfe053df3639f3cc398a302b705d29812ea3b31e647c87973331f1187e39e8974d32bf3faff343eb1897a3c604ef955145a915f12a942f02d5ffc77fdee0fabe05f97cff5340d546faba2218ee3da1cdb816e8bdc59be2ff92fd3e301cdf46c0e538aeb7c4e2537f6e54c26b121f84c0241790131f44e7ef1384e3f5c306fe2fe9fc7bd9ff26bf02f99991eac0ca7ef1199c864576f050fc9e8ca9eb0f8c7c97d1c62739aa94e27b777b64f9a3f78fdcff1f906778062780e011d1e0822e558067f810738841191a158fe11fd5e8195050802b18424a087c5a02e59) (zbw 0x1a5a45935d422042f05ebf2bb43151e523833595c35268e84da19a477a7a9a4e1d2c41046a643a02e5fd79fabf7e0be4fe3f9f23d8f8a3fae86263e265e241bc3bdd817bb23bfa7fa2fcf1007fb22f2272bfbebc7a5ef03e4bc3e72bd145e9fa2c0f3a5120801e13d93693cfa7e87de14404104f2e130611aa013c0bafaf722f86e4be78993e424d5afaa83901c79515064874f11ff93cd0ddd847852700100137894afdfc77da18a8794f5015595c3472548c826fef93d3d4d15029c3181e0d))))) (d 141 qZV (d 20 (zbw 0x69089d51c7c1539f57e363e58323b0e4762d091d124e05cb1a8c71fd8b28a891233d10f22fa55fc583ca090ba0f5068f8a6027e4612532054842db7c74945524a115d10711a1e1040bbc8ee1fbf6c7cb06a9d70e8e5cb3614fcb88513a14ea7efb46b08f82ab825f6e03e8aee8750d3e787d3e0f6b1e5054f448c8e794e0c7e588a4c319810fe8a478a4787253d93c251eff8128f52227e4c1a0fe0be91847e4c3d438f8ce2a513c58668fa334656a951c2484a6c4e02ff6a6c4cf4e240a89a805f1f89340cff822485e0ac4a2fbd7ca1ed446a0bd17df29221c4f113a954f6743c908d4e2243d3f587f3f4d973f32c9a7b8a79367d828d0e62a7a46aa51e4cfdec34cbc04711466c830c91189405c549f44fd3ff978b67384e29b6e4a00bf3eb02a000a6290b75e89a836e36818a287fc4eae487e57a0b70681a1e81a46b3b6214634463401779903f9fe999770e4cdba30a6db80f32f6451974a4918f1267f1d588f464ec08116050bb12223bec3f3e9cb9f4c9a70e0edcfc0fc016898f08a98a8e99f7c54b896119c828491008205fbf53f8e54f7c2fc40f4afc4af27bc60c3b0ae35faa660af93c8efcc393d87161d14f715fb06c4578d3c54fb5c3546a5c6002e20e3e65f7719a3c46d72481ce3bd4a072022c0a46439a4ebfa33d3c6ae52a0b428ce53223c3f3f7b6cbc93cf1362f520e71fd541c812c14991cf28a733037d3cd276a931333b691098b9542351e5c694f8395fabe4d92187abe542a2eafb61a91abd543e0158fa0c814027a8ac8f52ad7ea9555c2f028140668345786ef6743f8ff3f4fe353e9b2754323b520d1d944e485a312e4fa3ecf96ac193580061714aec418668804902e241fdf3f9e3f87f3fca3d970fccb5cf5462174c9f2023002e927d538982899fef603f02e400170a2cd908192241600bbfa7f57e24dd4fd38ba23ad0f65135502473027269e543888308bf7dc2c894c49c191b3b889217c7e8fef06cae48efc3c5d8be8561a71c6f743cfc6e30b11a60d51a9a65db7d5cce3370b0b19d8244e85ed7bf53f8e54f7c2fc40f4afc4af27bc60c3b0ae38baa660af93c8efcc393d87161d14f715fb06c4578d3c54fb5c3546a5c6002e4fe360f9662741f543a3f520c820dc3289c98b4621769f21fcc9a35650b8a5762103343c24017743b94f4f7f1bf5b9b6cdf2db45d6e1b91d4f5b0dc944ec222dd372a58d3b864d83674ac448b0691a676c05184ef220c1f8f636f132132f520e8feaa0c7f60a4a8e808e7e5f3cd0d5488c59381af9f810a0f88e7d0c3f83f486dd8fcb919afa2b1e4747ba1e3f3718589e063cc020abe9ee57c2c4788c49cfdedb2f24f3c4d8bd4839c7f5507204b0526473cda9ccb9df4f349daa4cfeda44082e39) (d 4 (zbw 0x44f2692f055f3a2c7726e134069c60d3e3709a3500d9a9e0838a79d2bdd0488d222d29f0fa48106452c24017751e0fd3e4d1b0f508f872b5097ac232f3f5691391313868985f3dc79bf44c3c5022c807522122e316041a97c2248abe901848a543202ecdc3f3b6637c5b036753c08b0dd06f8b63a41ba1fb8922106320493337e1313646d720643906041933602a4ef150f9fa2e4df86f9dabd5b1cdfa2981bd18ec904f830981a94fb22db49ac6feb96d117964831349a9e538698ab27dd8d4751b07f4fd3cb87ec69c231a741118401307c0f200d821499febc89ec989c1084f807840891009405f71f8fe9e5c7ec69c4634e821f170200987c1e40360851e7f7e49ecb88427c03c1c448804702f1c7753e9e2e3e1bf175db37cecae7d6f68b4a8a61306d0de96a1a0534535b447afec367b4578316cb64f37829ad80b139dd42fa77c1e1f37cd4f079cae8b785704010f49880f41047b7d3d4d3008209f8061fab71fd39f27cbf8d787167d88b7827b00200272261072040b8bf27d3ca35040813d80310e6fa5aae8760a8c22b8a8542290c824026204179aed05e3a879bddc794f827722eae0202626025e8ee226406872f48615a553e8a08c8fc4e464249ea44e44b3ce31fdd37cc7cc7e0ff3f9239731e62311f88147c4089c699c51c493e54e322716f7ed2663dbc49e24f9df69b45acc5ba2fccf116adfd9987c6c3369cde0d0346d1a9c08a1b41bc5a3a036741c6c45376ada1489ad685a06b361082821c1540bc71dca7d3ec783e0dfe0b89f7b1f7237f7781b2ba6ebfb726085c0308606e899e9d141b626791c8dfe6f4de4f0c44ce47dc133a79b24cf2354c77f349d4f953dd87ebe1b1ec6cfac327228f961e430f61ec01fe8c946da1b2c8c265864f57221cbf13d3e7ac3f89e3c9df13f260c9d851f930f50e3e6e0100026bf4392364a4d9d7995822548c254f292d14953d3e2ab7b7fb20c3f15e262db7637e5ba79f02371c3a171067ad0e8900209bc8ecbfbc847c9bf46fcb746eae74af0cd0bcce5ec8cd2dd4f6fdfbfefd6dc3e37f8b86dc7367ef0d8bbc31f74ef3b2237ebde373c7bcf8f6e2a20d974c3a63c70cdfd7bdd7cf9b242ce28786802e96ab507e74fd9173bcf791b0369eab63ef1366a41b9f90701843006453ee2aaad2ff5ef472646d1dbd0c453c941053e7c5253e46195e7e7aaeca7c917bdf237576738f4eaa60de41a9ae01a21a0368caee2d59ccce49df572f337394ba1a46aa4c741aacf8b26ab2324a7693b0547f29fd45c9bf0df3b0da7d5b1cdf3b314c0dfa9f083830980c94fb22e984c7f5fd8a2e91794f831199c8b82b49f5e3a8d4e3ea7e2c1e5047e0e470f29c1a1f2402ea2a1faba226b450e1701c46a603d02e6b79f07e89878a04e0740f1470339b8c4805aa1467ed0932d5f1681b49717a51600ee052d820e126809340268fce018102f489a024d0ce702687b590bd257a0af432c164d07021461a15e47d574471dcf25fe9dbf87c29fe6d86f96cd76f88edb6e5822e0308c1ba6e5f0365f17e8dfa3b6029db6a310df1b9ee3f6ccdf816a43baaf05e7d8707e57866d8f9657228e5eb0e49380100d39111d7ec19f504ccfd03d8be3f05e7d8bf2fc336c7cb3ec451cbd61c921f004034e44472fbf5f60cfa82667e820c7f7f5fe0c3dfbfefcff766fcee77b1f71f766cca77781a2300c86fa3ec6ebebf96fd37e774dd0d1a690ccfba0a91deffbefdffdfe3e117e9b99b6de26c845c1701f79bc3b238fbdde0dcfc7bc3e3f6e4880dad318a77c54fe79b577c4340690d473666c06a8de97e7aad94f245e6f136aece63ef5520dc8326b00c21806a32b7149aaa67259cddec5c8da4a5a1886b3c526aa4578ce49) (zbw 0x7934a38ea3f4e3c1f57e6c7ce193c8abe4ae80fc7a1a10cd0473fe396a2a28fd40e2878fe9c3dbfcd87ce190be1157c95cc7c03f0f41a10cd04737f5fd3515147ea0388d4e08805d28a8593560221fbf2e47c3e765edcb5f3d40327a4211bb4334563f3f42f1e8082443f4b10f1afbff3815c8de1fcfb2fdb6d782fe1a2888b808793849909b834dc869c8931fe7fa15e38419091091fc9688a94be4aa858d4753c0fd4fe6a1f5869e11af92ba07e0f40d0866823a1febe2275a07c0a8a7ea0408d0e08805dd87a3f0ff351f5869e235f25731f01f87a0d086682399fdfc49d6a2a29fa81dd27aa228e3d9fc2ffdf7f4de3e7fb66f9d9dd8fbbda9f7030b41a86f47d0d037b696cd7e5be9be769b4da989a5b169fb4b622b517750bf4fcfe7ec7e587217c6a1f4c5909e700ce63f6048a708453961a947a1d9b5844899d8840cd5009c05cff4fdfcfd8fcb31fc6a1f4c58f013ce019ccfd812281f108a72c3528f31fe766d61122cec44aa3e552f5c22c8e089fc2ffdf7f4de3e7fb66f9d9dd56089ded5760cc2686f48901037b096cd7e5be9be769b4dab0a65b139f84b622b517773a8bf3f3f7f4b81e1f95f363e74d48e1f9247e0fc7a221026d4be19ea1fd2c43ca1e3fcfdfbfa5cbf2fe6c7ce63c6a470fc92c3c07e3d1108136b3fbf867a8fe9621fb5f17fd87eff0ff1f06ffc6db789b2de05c061e530d08e29f6281b3f17f0c0fdb91401a06cc68531a677c517e79b436ac1fc691b119a83f54b86a76202085116eb20541601422d07a9612c0b04269fe31))))))) h (by decide +kernel)
private def zWK:=tree85 d (rL8 [qIO,qqw,qwF,quc,zZR,xL6,qhz,xGB,zsd,zFp,xvV,quA,xEN,qHf,xzq,jl1,jvQ,xxa,qZV,qmc,xAx] qIO).get (rL8 [(uB),(uOQ),(uav),(uIl),((fun t=>jU (t%268435456) (t >>> 28))),(uMp),(uOM),(uOR),(uAh),(uAi),(uOG),(uW5),(uF9),(uAW),(s 7 13 6),(uCs),(uW),(uJL),(uRA),(uFb),(uLS),(uTM),(uZR),(uNS),(uQ8),(uU),(uJ4),(uI9),(uY6),(uFJ),(uHJ),(uAT),(uCC),(uNE),(uDp),(uZT),(uDs),(uJu),(uEw),(uH5),(uDD),(uWK),(uLJ),(uAH),(uTL),(uPS),(uKv),(uE8),(uFM),(uGw),(uIs),(uLL),(uH6),(uLH),(uBC),(uQp),(uBG),(uTe),(uQY),(uMu),(uBy),(uCO),(uAK),(uWO),(uGv),(uHj),(uNy),(uE6),(uNw),(uVV),(uBZ),(uIr),(uCz),(uTA),(uQj),(uDg),(uQQ),(uJK),(uDH),(uZw),(uF4),(uQ6),(uQ5),(uDP),(uCl),(uI5),(uZS),(uWR),(uGM),(uLU),(uAY),(uWM),(uah),(uO1),(uKx),(uAp),(uEa),(uKT),(uWq),(uCp),(uBt),(uK1),(uN7),(uCo),(uO5),(uD3),(uFS),(uCu),(uJV),(uB3),(uGK),(uBR),(uCS),(uHH),(uBM),(uHD),(uOU),(uHz),(uCE),(uLY),(uBY),(uFF),(uAq),(uR3),(uCg),(uFN),(uaN),(uIO),(uaw),(uFZ),(uIT),(uFE),(uGU),(uFp)] (uB)).get (uB) 8 5 8
private theorem uCoS {c:Context} (h:known c (follow (follow (follow FBt.get 67 true) 120 true) 83 true)) : False :=
 Gap74.udq (d 151 qIO (d 115 (uB 0x59d0488) (d 14 (d 10 (d 4 (zWK 0x693c850ec75088544c17eb7f10e49f1be761b4fa2c728ec9a22211d14984c0949bb681a595fde5b1d921e514189249328151a44f22c8af3e0fe9fa79b0fb8d3846bd2ac200983e088807ca33fd7913d931782109f08f081121c11413f9617f37e9ecd9beec6d1b411719beed348df0debb4b411698df0d2b9441dbd6ced6cbb522e117400d294151bd60b629c7e3f1fd3cd8fb8d388d7a4be3c3c0f87c222349f3fbf24f65c7f85603813e4454223a83c3fd32d17e90e99beb61b2fba3439f2e5cdf5b469dd683dcf4d44285a2c39ff9bf1969b265fa6e786a31c807c04b4e838318977567827f58ff27613f3384e80a055abce49a5c2ad05284c3120c4264ff579c463d52833f820088eb8064080598d4d8b609c4479efe9a6c3d4283ed0356a13858209eb3a4fa7c6a49a5c4213a11e0e224381e82797e9a9b05ea85425e0ff10b460bd5446d590cf09b3d0374ed4931225d47c6a949a97f40de1028c408f0a21220164138b05465d0ea61827fb27c0f16689c98099f24e09d3d9a2cf5d6c93a1325acecd598b350c044b961b50fac9ce4a25265f6d9602c5665c452c919847bb0d3a4fe27f81c0c7a9d89f99c274050b9a63f46399c931c59cc7a31e0b9a21a135c953fdf9c4c7a9504fec832231f532196428c68806a04e449ecc4c8f941e5602011992dd7c8fa4245f4e41886c382c04fbf3e4c80750e4044808e820b08777039f8281520a8db5024541ba256c0c03031200381fdd4214805c4a7060e1c82a09877763f0fc3f25d6c7ce573a97dd11cf40cb8c4b8368c85547e182f5a0f02a0917590b198308d5089409c888a3912750d0ff0e3703f3078d83e5b33e6f2248e080d2e4c085309862cfec1807d3504081d0a2173402639840cd518aa09dfdb1fb7f4d18df930f1bc27844a72b122276bc224060c989525508fb7d79830f317448903cd79b0230463c2084a945d04f0110509a1c60586f12f42f2fc3fcd8f96cbd10e6f2250fa3d2e58699008f60cd91d83200909961c38b10fc33bc844e209817e0dfe6d86f96db7234374714f0d1dcbe514a891cdcb451402773c9b06cdb514a891a080251445441e05b0be4f144711147a2fd589294464a68116e2b2524808b434a1685727da7fd90ba25731689fe67d41c67c99dd217aba78a799c85c34890b867713e2c5213c1dce140991f3e13e64cebe4c04c442e8accf781238d331cc278a85865602277f8effc48e4cc82c5dfcf7b5abb53b4c616ae9eee2ee4606a770c07e494edb584d9d4a5fbc3bcca3db1829db302303a90a91f926b2c311b827bbf8eff8f39f64145df9eed6adc87449c5ab8551d8c62c2721e61490eda84232172fdc3b9a0b649c48778588582171aa0c011ca8a1d57f05fd8ff774b9b0bf574e280a9837eb2c963e32640fdc0e77012f04c828f148e6d1feb5c2e047e5c98eb84171c0eb743a2c0a4321662448380277617e2fc5f93756cbe6caea29bd5d454ed08cdc189b84b49214150d1f61611ead3c094c0c8dd1929388a00fc8889e8f27b7f02e280f81f648b7123505d4084d6aa06ce4884288238ff79328375c950a28118820ddbe522909f37e7b69b36df5b374a1822edd5a84d66d8a4b611722da51eead15486c7b64f356daa4bd245205e5c561f0fba45b8965d00c4bab8109c7f4a862c28927c81328db22409d54085b20a33540238271b1a8e3abc11d3f83f3e86de26ce420e47b411728512a4727639819e21809523c3803efedc3f37fc36f13319d0ae841c8f6822e50223a17c5104f1c9ccecfaf98199ad104f1e230171257a73f07ed1d159239e26c5e8423547db41174f352504748e23546b23109f30323b98525647b01062800f0a57) (d 20 (zWK 0x1dc7a873a9e422153513f9ff4cbf47f3cffbe3e5c578a1bfafe9e8dbf54944dbf3d207f3d2fd6be7e8bf4dbf1494949d287f45227ed24fe7fd32fd1fd33fdf8f9715e286febfa7a36fd525136fcf481fcf4bf5af9fa2fd36fc52525274a1fd1489fac1787e258a87959720a6b05e788e9d4904da19a8e7cf5344ebaa962199371785fc7233927b2fab6479238b07faf047df52037fc0072707fc11b342ff7b333c7fb0203b033f3114097fe7f5594987a9bd004d0f45e71189a20290269ebcfc0f9d21f64c4c1081ea3c838890f88c09da883f5f4d2e3e425f40d5a856209eb380a8cfd691724c98210ce2199277b0febe3e9fa4e216b1bc6cfdbc0841d83c47d54d4fe701fa9f9cb50fadb309a07b07ec93f080cb009a09909b50be93f5c1e3013ad06e02083d51401e420468905704ef7e11955f00783f33006126140c827f97d67475e3f3e5185e54ba05bcbc02c5f383d0988b88954c5a07f8fafe71f87e387215c710dd3007f73e4c9982e84718b17107d03e4275c7eafee3cba75c58b19c27212335422c82712fd33cffe0f1e25eed1e1f367a71c796bb072392e5f4f99d1e7d2fbff83cf9e5ce4723878e073f19144878fe3eb5b4eb02968e7ed8b00783f9d03c41d6ba2391a790a8586444d2ffaf5f9fa9c9be37cec364f2d9e1d15cff64d23e1c988c9876d037b6b57d7f68a765718706231189ed23791587f8393faffc37fb716d1be5b34c9b37dabcae689acfb2310c348522fb668526db27d7db06cf73bc1f606218863340d1a48d2dc420c6a906904e27f5e7f1bfc6f3b46f9d9ccb66fb45f5768b59f64c46129a7db6814ded93ebfb0d99bd97c3ec188c46368344a69a46f2300f74151a2d389a8603643c083404220276162088778b1a822756a658bd39345cf908be8195a82b1093ace94f4a9132c10833486439dfa6163dfc9a2e1f2142768195a8270b0424eb3a47d7d7a268b88419a41c44a704004ea444f617ca03f0915e446a17502135aa81a3a2404488210a211c7f793286c22448ca3a10619a20120138393f97dfcd21fa364da9be9b34c9b322d6e576c4d238c430361b8520d811688b3499a94f927d7f706cdb48c062188636cb75a44651be27f2fbf96c3f46c9b537d3669936645adcaed89a47188606c3716c08b4459a4cd4a7c93ebfb8366da460310c431b65b91a2686e2340d75294a74437a44da41202041219e22693a85e14fa68fcef938ad19e93e4cbf570b8bde8b10dc579754ae8b2511968b159bc5621ba1b640f852d72b91968b45879f61469c24c4a8c6c04e7f1ebf9faf471bf9383a1de11e18baf8b9c9d0c8c4e69610901e5e1e2eae569e3f0faf395a121203de47322b0c72fc2a3e9e3c0a7d1b8179a57f2a5729c4a4c5c94c8503c3d2f3d7d414153238a10a0179949f05e63c3d787dc565f2f9481493c50850850dc8c217cfd1fd21f05fba9a4a3eba8fbd7857c6eab90a26a3da22891a80676de2e6cd14a08d23509406e9b833a1474cea4ac7c44ba26891a84ec120f245b8bc43103d214725483a82765c92a70c43eb2e5d195532c44d0f5093900f3ccbab20481190440655943ce432f3ac83e1a5a10849c82621007a03945e198601909392a31bc1395f7f1f5b1eb0214cfbf06c4238342dc4a10a4d) (d 84 (zWK 0x1a8e875469782a4f297a0bc7c63f27039cc26fa711a0df26f37078dce577213844a42f437c3dc5e1108df8b5393eb1f89513d24123f20cc7e324918827f99400e153380993f57488c69e825e10088e72a889a6dfd4c9f4bc9b8b8fe70e3fe0c795ba34bf4e7c3dc397132b9f24e44b7abb971e43f35e48f4c9fec7f5344ae9038f13fa713898226ba74e273824cea74717a6930ba72e9a1023c40cfa7fab9c8c7c26efc4ac1034e166253a35027767e1fc6196a3eb0d3c5507c411ca5cc3c07960268540198c7f7f1274a89fa8488388d1008c09c8a1692f2382a72ea7d73ebdd2367a847c25c79342549deb05c480c3c023a5489966c02c5c5905112a0108139fc77e72587941217011687c4114927a99602d09006600afd7d44be005a8588308d5008a09c48a9f4d92664fb66fada394e36180a1bf3b5b01025cd96c301829ba21bf5ee7b34ce6035f6b41a00a644f34eea17eefb34537725053eb021544f5d24a8448ce6a62aa04c044a486d7f594f51499edb20229a331134cfc6bd7fbf453178a814564b0102d4a22495c589c363101963e144a4d5980d021105844132efefbfa7f79b13f260d389b810d73f97f2684b999fc7e35cd73061a3ebe8cd193afab3f560e4253a27827763a9792c070a8586561fbfe2d0f96cbc9146b82f6551054789236808bc8e7e7b4e7c11d72044922e21f18f2b1a770ba9c9f827e7bfc9b09f33238c42a9fed6e4325a093a413d0533f3e8019dfabcc2603bd7d06b8128000bd5f88b061c28be9fabf4ceb321ee848c0a9cce4d458991333338cc5394e1020c5dd2faf1163eceaccd58905fe34ee151e1f67a79498f546123b843645b9113d10f8fa77c48409b2646b0064ac8745dfe47bea727f827f9effc9ea3c04be6793c8805e5bd18ab3e68713b904fd05c41943200d9dfeaf9c2b80efd7f41f3838a0c01af72324ec46d2de177e9bd2fdca3fa7b267212301abc672630b1311199e56455eab97a8f97c39384ad1cfd1615d2b8576a6a8542cf97fbdfa3726ec6fcb71a4632a9b122eb795e71322fb726e045d1130100a2ba4004408b2f85beaf1fb73fb900294065814323195f1513d4bcf92bca3d9fd7a397c786dd0ff3bb6def9786de0bdda1fd25dfd1f80952be6debfad8d80bc89e55ddc3f07edfdf466fc9a37023d0fd71262499faf1eb0a002248dafeb30605f1932fb64097a3422494f0aee5e03bf1f8fde98d9f591925e3e4d8bb3be09e0bc542387b011d8617ccbc00ba28ae41864a7c4604e7e3f1fbd31b3eb2324bc7c99174419f04f05e2a2183d008ec30be65e005d149720c325402402733f35f35f53bb52e3867dd519b636175a77ad92d334ee4ec5d63c5284fc81069068edf31a8a1ed5faae1a4e432024d178a3852243) (d 116 zsd (d 87 (zWK 0x8e2f1ed0e690a9cbabf5e7d5f1865b1f3864f2a87c4b29740f2c09a2a00cc4be39283c04fd42443c45e3fc77f1865b0f9c3217c2a83e2594b98780f2c04d0a803319fd7f45427ea1220e2353e230276a3a87f5cfebf18687de1e7f71c7d94bb8995d43b6984b92cc07c7e4be7a1b7ec5f21b41c64a744904ffe3bf8c32d47d6190bc444d07c4b289e2f32c04d098803dccfebfa27fd620b20e2353a2302779089d42a1fc7be28b0a43c53e002996a109aa2409862418d41f293227495161051229b0f813bba44febf77f64b9c963ca8e0968f8aaaa3e58168b0026239e8f2a28a175f50910e9138e42fb7cff7dcfa603e45e15e4444d0dcc1cef00993130c7ec8b51a47edeccab5388487cfabe9d03d5e72d9f395d547ababa079609a542180afd343c04fd52843842e14547f1df2962a1e53d405565717254869209bfbe4f4f5345404f4ae1a20f7c3f87fddfcf7e79363e59f6328fc6ad7a03e5c0ba339df93e8f968d1a7009fd5c3d40e3fcff7eff5e09f7e646be4632261e86184e328652426a7e046646124cca2a42f1eae62666a49e6ae281ff7f1ebf03f2cf7f1a87d30178623f8478fc3e85ea8920857613a54e3cdfececd91c1033b10819a9e13c1397f9737e62f83e3f36bbc8d89b12ecf87f4c29a1b16e5310b80610c14d1b93e536d7cce6ccda86229e299d31f9b13628bc0c47dd7d2fbc6d781e653c16b54c629b721a23445a06149696bc6e0a50a09b1fc342d68b58496925d22f9799c6a7cb5d22e48b845e4652beb554d5a1df97dfeaf8fd48fca78520a48ea221a6dbcd494c26e66c9c91e9953122ee2a37f3dcca79f9338a55f1462811722d1efbfe5e9fd1fa1991b8ff7c0dccbd06c62499cdc594c8e0be664661125123506aa8a7e6fc7fbe74e86e7f350014531530a71188f3b4a24ea144d0f8649d659348d89ea4247e60826569444b9a19987d43cbcfd2457927ef0f13292859124efafe3bf2c7a51b2f542a232760813c7e5dcaa2263e227ebc13c4ab8980bdfaf543000bc8c489275c9fc9dff0ff87ef12d371b6fd6e1ba4e27bc1b095c97974a5ba364919cb52c257256dc26c914b6ea774111f3645939eee753d27fb797ccfe4e753b27e67327e13e13044d39eae98a46739d1ce1134599f0e50bc6f39fc8e4f9c2539cfe7d8251b16c371188e3851235) (zWK 0x562f1ecd43d0dfd78fd44cdc840406ba31900e41dc1a0f60c40ae0a199d018d99066791bf0e875505e0e2f9889aa3dd4fd1f47c66a8f4820b03a0fa4d49ea3e50e821feebb802fa218287f07ed7ff8791119d5c8aa05500dae457fe9a209a70bb2ab88a530bb12a8aad0ca42d1c0b97363053fcd8cd10f0785d5f1caa7e795172cd0268becd10e49a201f813bfa1f69aa1e910fa803a0dd1b5087e1f1f04e4c622fde98be00be886c9fd54d5a1bfd5f1fa91f94f0a4148fd10d36de6a4a61373364e48f4ca989177151bfd29f0e91338a55f14628117229a7729fe3f26668dcfef8374636625338f7136a68e1799a33112a24d40f5526a7f3ef82f54e4cddf9a80126a654c53916d37c71e8ee873a9a5fd73fafc1f1ae367ef1c7c7c608ee2e4f4c8336982388d1d59a97cf4b1328fb20e3253a238277ad03f87d9c2647c47e1e104854221280cae90c106a3e58e00a3f57ca28b1f10ed33bf3f848f427e02315282006425220602c86261600127577e82c7b0838d14c07a09d685074d4112404240461225a01e129012a383c97da1f4fe7a78c7ef0180c8679e1e3e4bf16f31c5b9195ec8be8e46139ab8babcde3f1a0d6cb70baafa572ae3e22b2577d3f9e9e31fbc06633cf0f1f2638b798e2dc8caf645f472309cd5c5d5e3f791c6b65b85d57d2b9571f114d27896a3a855fafa65d1e79fb1a7735e92fa7287db9e8c7a7c7beac8b8ba6e41fab21c2477f5fae8cbfa3069f1793064ec1935603dd38b505c999b3faccda3265e0173069d1b91111fbfcb91af918197b6178981a58189a7b801b9385940ba1aa7e3991a1a8298193a3b88864bdec7fa1fb66d43e9887eb208c17868370c5893f0b807fc1881a9c6917f7b32a14815f62103343c258278e03954d53f97dfd7e6b82e5188e66fa6cd362f55e4d8366d8362d95c635c2b15c0af45e9dceb4a7c93ebfb8366ba8c4f5cab5ac46046e27f2fbfafccf02c9b537d3669b1129726d1b06c5b1348e319604d92c3d2224d272a53e49f5fdc1b34d46279a008936a318c08f2338df1231)))))) (d 135 quA (d 142 qwF (d 21 (d 20 (zWK 0x793b8f422682fb7bfba98fefe9f6f346a51a4de60a737bfa995b2606ee83714e534de377cbdbd27a4f49cd8c9932d1a8f483909120bc09dd4d2cba63f879d45b35b130937dd8d8bad2c12f09e7f69a56242132b1304bc4bb55f1309deced0864cdf0484841f32b09292a218813c11fe37fa28c7fc18789eb46211a9b82440490110a0ba413249f3fe4662e489107891c11156fb505fa7f63f9337b45dbed1a951bcc14e6f2fa753162364c0de3714e534a6373f3ebf44f44e6c65a183d89ba73701c84a8c6004f7f4f2583fe6e4da9be9b32c8a74d814e8dfa6b284750940dcb7029d14e622dd4df3799db36d1370a1520a1a83b93ca70302d7693a9674c630aba135eaa261257b51523401eef8ba4d52890cde4e1e07b87b48ae9f5355b132ad5bc9ce05059e8fd312c7c7ead450c3c8f622286b2e402fd717398a4118f944d64a1605f85f46a23f1faf889d4fd64e502a2cf113aa0fe9827dbe4c8df243fa680c8bab0411840554658a484c27ebc821e44e8082090446c830c95109609cffa7fb85f8dfe6d9be5b33cb723437379a26928a69449b96e3495ff2fb60d9b68581a5b8286a17d4e05258e1444ea690fae7d7ba46cf509180b8f2e950423103582cc96c4189a7695226d82101f9192828895188e09de8eeef9e4f49e4fd779398da7d993a421e6fab494a011801be3788709ea1dead89acee6261f313838f0202d8d9195d1695f851be3dfc7d6c7ac08533f6c420cf20d2b7773e9a8ea1f0c7935f4f743dc3cfd8c5c7c84f0f2e9d2423523584f2746a44d3f38f9f148de464506112a2134138fc323f7f5a22fd1050ce13c055c5f92816910fc1b22e1a62aa1e431f6faf257171b6464840c95109e09dd4f4bf0d7e5f67e5f26be9f8f7fbc6d7ef1df1fb3733f5e3beef4be71320feefc8cfc7a040f40e1c8cdd140ebbdba1997e2f57ce7d18bfa32627e947a7e5e45c4311ca91ebc7af20609ea66475c95237e47041884a845004ef4332fef5e2662fe8c6dd08d4bd5891231422d58d5a54c05177edcc191b70508ba8523820c4254027827fa1ac7e7f26b270f7a1878af08f0c6c8d6367463742b884f13dad95bcabecc64e84f4711957ba9a4fae7d7ba46cf509180b8f2e950423103582cc96c493130ed2a44db040de464a0a22544230277a0be7f8f07e57c6c7cb27902e8fab912408e039702e3897349a23bb066d13b0ac191f888aa9e342f08e9f83f2be363e593c872397847911a48ace1c7b1d8333318122b1e1d29f4790a6c4225c7c845104867b41fc1f8fbf96447fc08121982227402975e2480b2421f41b10b832614a99063f67e2850ac2ecc8e442066a945604eff1f7f863ff0331dd0ce8c1c8fece4c227a19c6104f1c9cc40c7eef9ff91cd70827c626c22252970a3b) (zWK 0x1d4226972337d737d4f46f68d9bdd1a54989b030c6f2fa75315b078de1b8538c289d103726e77a75689b0c64e9c3c6e8c8684109518c609ddcfe3bfbf9b2793f5de9ccda7d9a7484dcdfad2528d254140df1bc43c9b7ab64d67de464e6263e64e0e2529296c6d195d08292231901397f9ff7effe0fc1fe4bf9ec3f9f40fe3813e93faee2e8ee64fa27c11e89f217a13e13bf879fa2be1ca8682884f027c715c8490d110d209c2b50e466fae6fa9eed345cdf3434948c4cc0c31bcbb4b518acc1fb5b0538c2cc90cda7b4b5344d86191c6f64643420a4a845f04ef621c8eadf2effeb9c95bc9e7a73539f4e62fe486966094a9e7e939d3f05f23bb19e7a3cf076e9295f981e7c3f12f37869b9a53787628763cf47f311d427bd0be5bf39e979362e7e64e41b97ab2499978b86ce4db48144c87edd861ec4dba7a2919144666f1a5e11c7bf4e4be1af9193c4248f6822e50a222148e52577ede606788602548f0f9979723c386f8fbf3676b0e4f62edfb626b5b2d0eda9eada8c3f40f53ca71873b526aaf0a65f7edf612478728ae2e530a68cee84149510d409da49fe3cfe765321993e661321de94079437d78cc922731a00f65b01dd0f2da1b4394febf34ba5c004fd91da22b327113e1a8e479fc7a7f4fe4d53ea64502781a240ee89eae92312d127329818d1dce892832efafcd26930491c8e490491fe22d31f7f3b93ff7fcfe7f33fc9d93f33993f5304dd37f5d314cfb44c460180df46f843d26f3745ca7f8f88e9384e73a2de13218862dc37476c46862e14ffd7fbfbfd0ff7fd47f5e7e02fcf029d27fbd5d1ecc9f44f823d14e42f427c201fc8ff5fc7cfd13f16543414427813e38ae4248688c6b04f72394fc79e7ea3f3e6452d4e2520f222219a0168281c4479f6845e48504ec8e287e65e619a5c46321e687e4cde69c9e5285286f605085c85cfcc8ef223cb0f6a0e476fe3efcec9aa6f4d068940a60686030a37d68b48c5731ecb6053461331218d8ff7ebed46a14c188edb2390c8b6c1df0ee962e0df3fdfc7b7e6ff6d4de0de767b05a6c1329fb5316d685b437a4c9c0e15a4df57d837c12ded684677fc08acbfe3463f7e11d7af2fe6a81b398fa8134733111e88cc1140ac1e89abe2fd9e333522b1e212f77f3d02ffb1fb8bf117e8b305f158ee0390a0ea3e4284e7580a180204b8ba95085fa31f118e8b22ca510418f8aabbf9f9fc1d5fefdfefcbe4ff0ea30d89cde0f41812d23eb8c448e3323a23821a25960d422a713fe7298d0fe068f108a3d44605ce16e4729f8f3cfd47e7cc8a5a9c4a41e444433402d0503888f3ed08bc90a09d91c50fccbcc334b88de43cd09c99bcd393ca50a50dec0a10bb7991de447617e2b)) (zWK 0x681ffabfdcbefc965e412578a8549e154402ee3846a4a1032ee7aee2058073f3feaa550af1775ce276608a4e3c586508b01234be7e59d0f282a9a01b69e485c9b5b36fe7afa85bc1b5a5c2e70ef67c353fc7df89f57e7e4f084fa277ca2d0c8633462eb38b498d566367629e37d5d809c338c6aa5c4943eea832a04508894532ffb32ff9e43fc843f4b31197e131f8197ec65fb16ae4411859ee832bccdae64596cb3dd1cc03801c0e7973c167b816af9ce85f265fe7e98fde5c32e654de2cf747300e10709ce0e7239cc43926a989e04f1e900e29f7f027cfcfe2589e52434e89026332f9082552994da61d2f950df02891492526534b890dff8503ecf8e27e3dfc2dc4911254403165f04089326cc29a339f5d889228c9a5c3f54e381fc1f87fddfe361f2cfc5c90e3d7caf2e5c0004e02f7da0fcf62c18b4e5c010676222837243fc487f084fa3b7c854f9f8a6388b0378a8af0298c86c4487d0b7a0d1fa7ca0753bc61069c248d1fa79a3f677695d457c0d8c2446d5b7c81a3faf0e49a9c1f813c55eaf1f3f1fa7217c35f23131f88389ab85a08bb39385052399e09e47a666660e4e148f119bbf75738fe7d4c9de2553d24523f204c52b302a1082552994da667293c2a9349a426534b88cdbc7d9f8f0fd7ca3225682bd5e7d3ec9f3a5c226ce4222108c200d88a0ac0935ff6f9f96743ca0aa6806da7921726d6cdc79e9ea16f06d6970c1abefabf9f8fcb9092fc0bf48d7026ce8c8d3d974936b5936ce606f4f5fbd425c4dad4b888d3dffbf1be6f2148ff8fd985ae4115b5270760d90aaed915c550a6f3ff1c81c42abb3280a5f5444b68e54bfd7fc7ea726fadf1b3baec30eaead63361d29f61e184986b497e7edf4753bb861e7cc244867e25))))) (zWK 0x873ba34228e0a9a077f53fdcbf7e4596c46353c521493a14a1a0a7c7346925046218d410e98c8a7c3506134cefd4a5285ac5058c43339a22fc2f042f05864bfebdf8fd1734d5bf0dcd7a1b1a0d35f4db0d69d53e8374c309d300c2a4d7f3f6fd1d176d789d7221443fa658445b84f7faff8fd872a7d37c6cee8538d876e8e37ed950fef173a276f36bb42fcfcdf4761e7dee85b1315f6228c1f3bfebe7e3f397927fd45f88b9bbc41a913347227e899334e66319a913371702491dc9fc877f3f45fa39d2e4cc5b349fc2301fe3c0ee24911be0bb4850ea78a9cf57cb1e612380957914781f8e87c11fe321640a70509a970d0138f857efe2c3ca090ba00957485cc5807f96c086fd7d4945386103dd42e1a9e3aef2b2f342a97480ba3b1a4849154510ba2249c43cff46974a08a143393221aa713f8f7fc9613cc8490e683748013a398c9208908b90e618a10275c211c41d387d7e52558a0a0ce11914603cb178f67f11ffbfdfebe0a7fa998d229f34ce3a9b0187dea454abbe07c830e868df8d0de647f1f7c8fbca614cfea0b37c5f45f338beffd5c3e470a3ebf45f83ff2d85f2b11b146e847d23d445246411d992e8d4b8f897f6f99b08e62319da2271b7755e0abfdfbfd9fd701f917c6c1f2c5907d91e81f7e1f14492413b49c98d463887fbd9c474499e889afdff055fefdfecfec7e47f1b07cb163c03ec8f40fbf0f8a24920dda4e4c6a31c43f03fcece23a24cf4420668885704edf3f2ff2f17d3e0a7f36c37cb66ba1a3b9be916cbe23fc9b90a72dab6029c9bf22fd7cc38dcdb4ecfe21be702bb622ebef550dfe7e8fe0d8e9d7c30ff29b14f95334743ef1a214edbe3f7d099206428760c94e81a94e35c46fe08fd7db1c133b2594706206338688d679ca7f9f91fc6c54e5f0d1fe29b53c4a66474fb834414edbf1f9f41324064a1981914e80d4538ab894fe23e5f98382f3b9611c0c4063383446e7ce347f3fb3fc522a7efc7fa3b347e74719d7c68e1678852870da3d769a3908a31791e2f4386d246a48bfb0600442d1f959fe1c9759df9c5e51799c8bf23c3df12287647054d445ebc7f33553ca2ecdf5b0d91da1a3a39be764d11bd0def7113068b408b995e14dd11575fda29f3710d222d506867175eb8a7d7fc6eaa7945d9beb64fd86aa8e53e1bd0c2f7f170a0d008b995e14dd08df247b3ecd4f9bf8a1116a834338b2f3c58d274449d5444c55bd07e0996e24091c0423d12405124a004034650415d9af946a09a3c3b76e4f85377f0e7ef4f59bce8694ab022a3a99d261294532418580de1ba452cb7d437ac46f1e243c79aeabc23a7707e57c36f132788491ed045ca14444291ca58e606788602548f0e80faf08ebdf8707f0dbc4c9e21247b4117284301110a472933af5f3033c512a4787ccbd28922d2157fbf53ca2f0df3b0da8de9a195c737cec9a237a1bdeaa160d222e65785374437e3acb68a7cd543488b541a338b0efdd8ea1d4e7d5f85b8902ac80323f1240593505119260210fab91a55280288f0e5dbbc2ff059c4404a484e800c8ee224026463e43308508644c0206bf5f141542847880ebc88a9ff2b9479f139f9c461a71ee8317944f948caa9a62eb134379c8e073579ca0655240a19c4774ef6128f7fa1f81fe36f131b417a90723daa83902582932393dc5c8fede670aa4c8f101cfb7e3f7e8fe37fb6cdf3b6d99bd1d4f3626f499a6253c37a45bd9b49beaf32378d9a9e11c1894e9a2d338a6e5e4855a4d)))) h (by decide +kernel)
theorem uCjP {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51:ℤ}
 (r0:weu x33 x10)
 (r1:wdV x33 x10)
 (r2:0<=x34)
 (r3:wpb x34 x33 x47)
 (r4:wk6 x34 x33 x47)
 (r5:wdf x37 x10)
 (r6:wuj x37 x47 x33)
 (r7:wqZ x37 x10 x47 x33)
 (r8:0<=x38)
 (r9:wiO x38 x47 x10 x8)
 (r10:bZx x38 x47 x10 x8)
 (r11:weu x38 x26)
 (r12:wzr x39 x33)
 (r13:ze5 x39 x33 x8 x30)
 (r14:wyq x39 x33 x8 x30)
 (r15:zkP x40 x8)
 (r16:wdH x40 x39)
 (r17:wye x40 x8 x39)
 (r18:woR x41 x51 x2 x29 x3)
 (r19:0<=x42+x0+4*x3)
 (r20:zbz x42 x45 x51 x0 x3)
 (r21:wpJ x28 x43)
 (r22:wqA x29 x35)
 (r23:wiO x36 x47 x10 x8)
 (r24:bZx x36 x47 x10 x8)
 (r25:weu x36 x11)
 (r26:we7 x8 x12)
 (r27:web x8 x12)
 (r28:woy x2 x3 x13)
 (r29:wwy x28 x50 x14)
 (r30:wjT x5 x15)
 (r31:wjT x6 x16)
 (r32:wjT x7 x17)
 (r33:woy x28 x50 x18)
 (r34:zTw x28 x50 x18)
 (r35:wwQ x15 x19 x20)
 (r36:wwy x2 x3 x21)
 (r37:qna x2 x3 x21)
 (r38:we7 x21 x22)
 (r39:web x21 x22)
 (r40:we7 x15 x23)
 (r41:web x15 x23)
 (r42:we7 x14 x24)
 (r43:web x14 x24)
 (r44:we7 x16 x25)
 (r45:web x16 x25)
 (r46:0<=x8)
 (r47:0<=1+x30)
 (r48:wnY x8 x30 x44 x49)
 (r49:wik x8 x30 x44 x49)
 (r50:weQ x47 x44 x28)
 (r51:wed x47 x44 x28)
 (r52:0<=x33)
 (r53:wdV x33 x47)
 (r54:wwq x10 x31)
 (r55:wyB x32 x34)
 (r56:0<=x49)
 (r57:wgY x49)
 (r58:0<=x51)
 (r59:who x44 x9 x0)
 (r60:wed x1 x9 x29)
 (r61:zkw x47 x33 x10 x8 x2)
 (r62:whw x37 x8 x2)
 (r63:whN x44 x28 x8 x2 x26 x1)
 (r64:wdf x45 x40)
 (r65:wiF x45 x3)
 (r66:wkO x46 x41)
 (r67:zf2 x46 x42)
 (r68:0<=x28)
 (r69:wdH x49 x43)
 (r70:wdf x0 x35)
 (r71:0<=x46)
 (r72:0<=3+x3+x31)
 (r73:0<=x45+4*x2)
 (r74:whN x44 x28 x8 x2 x11 x1)
 (r75:wnn x5 x31 x8 x2)
 (r76:wqo x5 x31 x8 x2)
 (r77:wlJ x6 x44 x28 x32 x8 x2)
 (r78:wmP x6 x44 x28 x32 x8 x2)
 (r79:wki x4 x44 x28 x3 x8 x2)
 (r80:wk9 x4 x44 x28 x3 x8 x2)
 (r81:wj1 x7 x44 x28 x50 x8 x2)
 (r82:zbh x7 x44 x28 x50 x8 x2)
 (r83:wjW x5 x6)
 (r84:wjW x6 x5)
 (r85:wh8 x5 x6)
 (r86:wfS x4 x7 x6)
 (r87:wfS x6 x4 x7)
 (r88:wh8 x29 x51)
 (r89:wdH x28 x29)
 (r90:wdf x28 x29)
 (r91:wdH x49 x0)
 (r92:wdf x49 x0)
 (r93:zjT x32 x46 x44)
 (r94:zRG x46 x32 x44)
 (r95:wdH x50 x51)
 (r96:wdf x50 x51)
 (r97:jox x31 x46 x8 x9 x44 x12)
 (r98:wsp x2 x3 x13)
 (r99:zfY x28 x50 x14)
 (r100:woF x5 x15)
 (r101:woF x6 x16)
 (r102:woF x7 x17)
 (r103:0<=(-8)*x18+x48)
 (r104:xuG x15 x19 x20 x27 x17 x16 x21 x22)
 (r105:qoJ x15 x23 x16 x27 x17 x14 x24)
 (r106:xqJ x16 x25 x15 x27 x17 x14 x24)
 (r107:0<=56+17*x31+(-1)*x32+(-20)*x46+2*x8+10*x9+(-3)*x44+6*x12+x50+2*x2)
 (r108:0<=31+9*x31+(-1)*x32+(-10)*x46+(-1)*x8+4*x9+(-1)*x44+6*x12)
 (r109:0<=23+7*x31+(-1)*x32+(-7)*x46+x8+3*x9+(-1)*x44+2*x12+x2)
 (r110:0<=6+2*x31+(-1)*x32+(-1)*x46+x9+2*x50+(-1)*x2+x48+4*x27)
 (r111:0<=59+17*x31+(-3)*x32+(-16)*x46+(-1)*x8+10*x9+(-5)*x44+12*x12+2*x2)
 (r112:0<=-6+(-2)*x31+x32+x46+4*x9+(-2)*x44+(-1)*x8+2*x12+(-2)*x50+x2+(-1)*x48+(-4)*x27)
 (r113:wmN x11)
 (r114:zvb x28 x50 x18)
 (r115:woo x38 x26)
 (r116:xPW x10 x12 x44)
 (r117:bZV x24)
 (r118:(0<=-2+x28+(-1)*x50+(-1)*x18+(-3)*x14+(-1)*x24\/0<=1+(-1)*x28+x50+x18+3*x14+x24))
 (r119:bZV x23)
 (r120:wyk x50 x18)
 (r121:bZa x10)
 (r122:VFj x46 x51 x33)
 (r123:zhZ x16 x25)
 (r124:wgM x17)
 (r125:wn7 x8 x12)
 (r126:(0<=(-1)*x28+x50+8*x18\/0<=-1+x28+(-1)*x50+(-8)*x18))
 (r127:bZa x22)
 (r128:je0 x13 x21 x22)
 (r129:zdd x36 x11)
 (r130:zdd x33 x10)
 (r131:wj2 x21)
 (r132:wgM x13)
 (r133:(0<=-1+(-1)*x2+x3+x13+4*x21+(-1)*x22\/0<=x2+(-1)*x3+(-1)*x13+(-4)*x21+x22))
 (r134:(0<=-1+(-1)*x2+x3+6*x13+2*x21+(-2)*x22\/0<=x2+(-1)*x3+(-6)*x13+(-2)*x21+2*x22))
 (r135:zhZ x13 x22)
 (r136:bZa x24)
 (r137:wn7 x14 x24)
 (r138:wgM x23)
 (r139:wgM x26)
 (r140:wqL x11)
 (r141:bZa x12)
 (r142:woo x18 x24)
 (r143:znd x10)
 (r144:wv9 x21)
 (r145:wn7 x15 x23)
 (r146:jx3 x36 x11)
 (r147:wgM x10)
 (r148:zHt x30)
 (r149:wwj x16)
 (r150:(0<=-1+(-1)*x15+x23+(-3)*x16+(-1)*x25+x6\/0<=x15+(-1)*x23+3*x16+x25+(-1)*x6))
 (r151:(0<=-1+(-1)*x40+x8+3*x2+(-3)*x3+4*x13+x5+3*x15+(-1)*x31\/0<=x40+(-1)*x8+(-3)*x2+3*x3+(-4)*x13+(-1)*x5+(-3)*x15+x31))
 : False := by
 have r:present (eb0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51) FBt:=⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,⟨r12,r13⟩⟩⟩,⟨⟨r14,r15⟩,⟨r16,⟨r17,r18⟩⟩⟩⟩⟩,⟨⟨⟨⟨r19,r20⟩,⟨r21,r22⟩⟩,⟨⟨r23,r24⟩,⟨r25,⟨r26,r27⟩⟩⟩⟩,⟨⟨⟨r28,r29⟩,⟨r30,⟨r31,r32⟩⟩⟩,⟨⟨r33,r34⟩,⟨r35,⟨r36,r37⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r38,r39⟩,⟨r40,r41⟩⟩,⟨⟨r42,r43⟩,⟨r44,⟨r45,r46⟩⟩⟩⟩,⟨⟨⟨r47,r48⟩,⟨r49,⟨r50,r51⟩⟩⟩,⟨⟨r52,r53⟩,⟨r54,⟨r55,r56⟩⟩⟩⟩⟩,⟨⟨⟨⟨r57,r58⟩,⟨r59,r60⟩⟩,⟨⟨r61,r62⟩,⟨r63,⟨r64,r65⟩⟩⟩⟩,⟨⟨⟨r66,r67⟩,⟨r68,⟨r69,r70⟩⟩⟩,⟨⟨r71,r72⟩,⟨r73,⟨r74,r75⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r76,r77⟩,⟨r78,r79⟩⟩,⟨⟨r80,r81⟩,⟨r82,⟨r83,r84⟩⟩⟩⟩,⟨⟨⟨r85,r86⟩,⟨r87,⟨r88,r89⟩⟩⟩,⟨⟨r90,r91⟩,⟨r92,⟨r93,r94⟩⟩⟩⟩⟩,⟨⟨⟨⟨r95,r96⟩,⟨r97,r98⟩⟩,⟨⟨r99,r100⟩,⟨r101,⟨r102,r103⟩⟩⟩⟩,⟨⟨⟨r104,r105⟩,⟨r106,⟨r107,r108⟩⟩⟩,⟨⟨r109,r110⟩,⟨r111,⟨r112,r113⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r114,r115⟩,⟨r116,r117⟩⟩,⟨⟨r118,r119⟩,⟨r120,⟨r121,r122⟩⟩⟩⟩,⟨⟨⟨r123,r124⟩,⟨r125,⟨r126,r127⟩⟩⟩,⟨⟨r128,r129⟩,⟨r130,⟨r131,r132⟩⟩⟩⟩⟩,⟨⟨⟨⟨r133,r134⟩,⟨r135,r136⟩⟩,⟨⟨r137,r138⟩,⟨r139,⟨r140,r141⟩⟩⟩⟩,⟨⟨⟨r142,r143⟩,⟨r144,⟨r145,r146⟩⟩⟩,⟨⟨r147,r148⟩,⟨r149,⟨r150,r151⟩⟩⟩⟩⟩⟩⟩⟩
 exact (xt7 67 uCoP (xt7 120 uCoQ (xt7 83 uCoR uCoS))) (load r)
private def zB6:=tree85 d (rL8 [xxQ,xkn,joX,jt9,xEU,jwJ,xKe,jkc,xHQ,xKV,xuL,ju5,jnk,jIv,xEI,xzv,jCr,xB7,qWB,xar,quS,qNc,xGM,jgw,xxm,xvO,xLU] xxQ).get (rL8 [(uBD),(uJq),(uZz),(uFU),((fun t=>jU (t%268435456) (t >>> 28))),(uCS),(uG9),(uSe),(uF6),(uA2),(uDu),(uD0),(uA8),(uRX),(uD2),(uBB),(uLD),(uTn),(uAn),(uLH),(uFT),(uN6),(uBo),(uEB),(uBd),(uD1),(uEK),(uXB),(uC1),(uFN),(uKH),(uGr),(uAg),(uKl),(uQa),(uHy),(uDw),(uCK),(uGK),(uHz),(uQQ),(uR9),(uB1),(uGS),(uIa),(uHn),(uEO),(uBe),(uBp),(uZZ),(uCH),(uLX),(uWd),(uAG),(s 4 12 19),(uIS),(uAX),(s 7 12 4),(uMk),(uJG),(uLY),(uGO),(uMg),(uEG),(uJ6),(uSW),(s 4 9 29),(uAv),(uTG),(s 5 11 15),(uLL),(s 4 11 24),(uDA),(uJ0),(s 4 14 28),(uDe),(uG5),(uTf),(s 5 11 18),(uLm),(uNI),(uIy),(uLI),(s 4 9 26),(uP5),(s 4 8 26),(uCs),(ubD),(uLf),(uFs),(uRP),(s 4 10 22),(uGc),(uK0),(uQo),(uOi),(uNE),(uDv),(uLv),(uTh),(uW0),(uPN),(uGf),(uRo),(uW5),(uTj),(uHX),(uL0),(uLS),(uRA),(uaQ),(uAf),(uF5),(s 4 12 24),(uS2),(uCO),(uK),(uUe),(uPB),(uAK),(uFw),(uB4),(uNM),(uaU),(uAH),(uCZ),(uIM),(uG8),(uGR),(uRO),(uE9),(uAB),(uBc),(uA5),(uIR),(uJ2),(uHY),(uJF),(uHi),(uFG),(uSy),(uXu),(uTE),(uHH),(uA1),(uBX),(uDq),(uGs),(uBS),(uDi),(uHm),(ua7),(uTX),(uTT),(uVU),(uRm),(uag),(uPC),(uGd),(uPA),(uCu),(uBA),(uUC),(uLJ),(uAF),(uTl),(uIO),(uR3),(uGN),(uBr),(uHD),(s 6 12 8),(uH7),(uYk),(uDD),(uCo)] (uBD)).get (uBD) 7 5 8
theorem uCjQ {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47:ℤ}
 (r0:wdV x32 x10)
 (r1:0<=x33)
 (r2:wpb x33 x32 x43)
 (r3:wk6 x33 x32 x43)
 (r4:0<=x35)
 (r5:wiO x35 x43 x10 x8)
 (r6:bZx x35 x43 x10 x8)
 (r7:weu x35 x25)
 (r8:wzr x36 x32)
 (r9:ze5 x36 x32 x8 x29)
 (r10:wyq x36 x32 x8 x29)
 (r11:zkP x37 x8)
 (r12:wye x37 x8 x36)
 (r13:0<=x38+x47+x2)
 (r14:woR x38 x47 x2 x28 x3)
 (r15:wqA x27 x39)
 (r16:wpJ x28 x34)
 (r17:we7 x8 x11)
 (r18:web x8 x11)
 (r19:woy x2 x3 x12)
 (r20:wwy x27 x46 x13)
 (r21:wjT x5 x14)
 (r22:wjT x6 x15)
 (r23:wjT x7 x16)
 (r24:woy x27 x46 x17)
 (r25:zTw x27 x46 x17)
 (r26:wjT x4 x18)
 (r27:zqa x4 x18)
 (r28:0<=x14+x18+(-2)*x19)
 (r29:wwQ x14 x18 x19)
 (r30:wwy x2 x3 x20)
 (r31:qna x2 x3 x20)
 (r32:web x20 x21)
 (r33:we7 x14 x22)
 (r34:web x14 x22)
 (r35:we7 x13 x23)
 (r36:web x13 x23)
 (r37:web x15 x24)
 (r38:0<=x8)
 (r39:0<=1+x29)
 (r40:wnY x8 x29 x40 x45)
 (r41:wik x8 x29 x40 x45)
 (r42:weQ x43 x40 x27)
 (r43:wed x43 x40 x27)
 (r44:0<=x32)
 (r45:wdV x32 x43)
 (r46:wwq x10 x30)
 (r47:wyB x31 x33)
 (r48:0<=x45)
 (r49:wgY x45)
 (r50:0<=x47)
 (r51:who x40 x9 x0)
 (r52:wed x1 x9 x28)
 (r53:zkw x43 x32 x10 x8 x2)
 (r54:whN x40 x27 x8 x2 x25 x1)
 (r55:wdf x41 x37)
 (r56:wiF x41 x3)
 (r57:wkO x42 x38)
 (r58:0<=x27)
 (r59:wdf x45 x39)
 (r60:wdH x0 x34)
 (r61:0<=x42)
 (r62:0<=3+x3+x30)
 (r63:0<=x41+4*x2)
 (r64:wnn x5 x30 x8 x2)
 (r65:wqo x5 x30 x8 x2)
 (r66:wlJ x6 x40 x27 x31 x8 x2)
 (r67:wmP x6 x40 x27 x31 x8 x2)
 (r68:wki x4 x40 x27 x3 x8 x2)
 (r69:wk9 x4 x40 x27 x3 x8 x2)
 (r70:wj1 x7 x40 x27 x46 x8 x2)
 (r71:zbh x7 x40 x27 x46 x8 x2)
 (r72:wjW x5 x6)
 (r73:wjW x6 x5)
 (r74:wh8 x5 x6)
 (r75:wfS x4 x7 x6)
 (r76:wfS x7 x4 x6)
 (r77:wfS x6 x4 x7)
 (r78:wh8 x28 x47)
 (r79:wdH x27 x28)
 (r80:wdf x27 x28)
 (r81:wdH x45 x0)
 (r82:wdf x45 x0)
 (r83:zjT x31 x42 x40)
 (r84:wdH x46 x47)
 (r85:wdf x46 x47)
 (r86:jay x30 x42 x8 x9 x40 x11)
 (r87:wsp x2 x3 x12)
 (r88:zfY x27 x46 x13)
 (r89:woF x5 x14)
 (r90:woF x6 x15)
 (r91:woF x7 x16)
 (r92:0<=(-8)*x17+x44)
 (r93:xuG x14 x18 x19 x26 x16 x15 x20 x21)
 (r94:qoJ x14 x22 x15 x26 x16 x13 x23)
 (r95:xqJ x15 x24 x14 x26 x16 x13 x23)
 (r96:0<=48+17*x30+(-1)*x31+(-20)*x42+2*x8+10*x9+(-3)*x40+6*x11+x46+2*x2)
 (r97:0<=15+7*x30+(-1)*x31+(-7)*x42+x8+3*x9+(-1)*x40+2*x11+x2)
 (r98:0<=6+2*x30+(-1)*x31+(-1)*x42+x9+2*x46+(-1)*x2+x44+4*x26)
 (r99:0<=9+4*x30+(-2)*x31+(-1)*x42+(-3)*x8+(-3)*x9+10*x11+x2)
 (r100:0<=43+17*x30+(-3)*x31+(-16)*x42+(-1)*x8+10*x9+(-5)*x40+12*x11+2*x2)
 (r101:0<=-6+(-2)*x30+x31+x42+4*x9+(-2)*x40+(-1)*x8+2*x11+(-2)*x46+x2+(-1)*x44+(-4)*x26)
 (r102:bZV x19)
 (r103:zvb x27 x46 x17)
 (r104:zhZ x15 x19)
 (r105:bZV x16)
 (r106:zhZ x11 x40)
 (r107:wn7 x8 x11)
 (r108:bZV x13)
 (r109:bZV x17)
 (r110:xPW x5 x14 x22)
 (r111:(0<=-1+x27+(-1)*x46+(-1)*x17+(-3)*x13\/0<=(-1)*x27+x46+x17+3*x13))
 (r112:bZQN x24 x26)
 (r113:(0<=-1+x15+(-1)*x18+x40+x27+x31+x3+(-1)*x42\/0<=(-1)*x15+x18+(-1)*x40+(-1)*x27+(-1)*x31+(-1)*x3+x42))
 (r114:wj2 x16)
 (r115:VyL x27 x46 x17)
 (r116:zeo x23 x17)
 (r117:bZV x23)
 (r118:wn7 x14 x22)
 (r119:bZa x16)
 (r120:bZa x12)
 (r121:zhZ x12 x21)
 (r122:wj2 x10)
 : False := by
 exact Gap74.uci (ebw x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47)
  (efA9 (l (q XnE)) zgQ (l (q (jV0~zQ5~wlm))) (l (o zuZ (q (jV4~zuN~wpe)))) zBo (l (q (a (wgN~wpe~jVB) (v 8)))) (l (o zNv (q (whJ~wlm~jVD~jVA)))) (l (q (qTB~wzA))) (l (q (Vp0~qAi))) (l (q (wh9~wgG~zQ5~jVA~jVd))) (l (o (q (XaC~xHb)) (q (a (a (FiV~zuN) (v 8)) jVw)))) (l (q (VQz~jVA))) (l (o (q (a XmP (v 8))) (q Xl1))) (l (q (a (wgH~wrs) (v 2)))) (l (o (q (wip~ws0~jVH)) (q (wip~jVz~jVP)))) (l (o xIq xh9)) (l VOy) qUr qfG (l (q (zG0~qmz))) (l (q (jVX~wtB~zky))) FiP VWo (l (q (a (v 7) zlh))) (l (q (jVX~wtB~xFo))) (l (q (VXg~wps~xHj))) (l (q (a (v 4) zMR))) (l (q (xMu~zEo))) (l (q VPy)) (l jV4v) (l (q (zG0~zMt))) (l (q (XiV~zMn))) (l jVis) (l (q (jVK~wlj))) (l (q (zBf~woi))) (l (q (jVL~wk7))) (l (q (zxo~wmX))) (l (q (zDE~wpd))) woe (l (q qzK)) (l (q (a (a (a (v 8) jVd) qQx) wok))) (l (q (jVA~jVw~qtR~wlk))) (l (q (wlm~wkY~wxt))) (l (q (wpe~wh6~wvm))) zrI (l (q (jV5~qpv))) (l (q (qLw~jVa))) (l (q (a (a (k 2) jV1) jV0))) xrM (l (q (a (k 1) wok))) VMA (l (q (wh6~wgb~jVj))) (l jVhc) (l (o (q (wlm~jV5~jVD)) (q (XhX~jV5~jVA~jV8)))) (l (q (a (a (a (a (wkY~jVm) (v 8)) (v 2)) jVv) (v 1)))) (l (q jXH)) (l (q (Fb8~wmg))) (l jV3v) zfE (l (q (wok~wgW))) (l (q (a (v 0) whp))) qCw (l (q (qHn~jVa))) (l (q (wia~wmr))) (l (q (wlU~jVy~wf8~wmr))) (l (q (wkw~jVa~wgA~wtK))) (l (q (wkI~wkY~wxt~jVt~wf8~wmr))) (l (q (wkC~wh6~wvm~jV1~wgA~wtK))) (l (q (a (a (a (a (a (v 4) wkY) wxt) jVP) (v 8)) jV7))) (l (q (a (a (a (jVY~wh6~wvm) (v 3)) jVA) jV8))) (l (q (a (a (a (a (a (v 7) wkY) jVm) wtB) (v 8)) (v 2)))) (l (q (jVF~wh6~jVX~wps~jVA~jVH))) zMC zq7 zxJ zu9 (l jOG) zlT (l (o zpl (q ws0))) jTp Vth (l (q (wlk~jVj))) (l (q (a wok (v 0)))) (l (q (jV1~zuL~wkY))) (l (q (wps~ws0))) (l (q (wtB~wrs))) (l (q (a (a (a (a (a (a (k 48) (m 15 jVa)) (m (-20) whZ)) wf8) zy3) qtR) wgh))) (l (q (zQs~zUO))) (l (q (jVm~wps~zuz))) VNX XfR (l (q (jVF~zeU))) (l (q (xFo~woz))) (l (o (q (VPy~jVV)) (q (jCT~jVS~wlH~jVV)))) (l (o (q (jVK~wlj~jVM~jVV)) jV49)) (l (o (q (Xlg~jVK~jVV)) jV49)) (l (q (a (a (a (a (a (a (a (a (a (k 48) (m 17 jVa)) jV1) (m (-20) whZ)) wf8) qHV) (m (-3) wh6)) qfk) wps) jV7))) (l (q (a (a (a (a (a (a (a (a zzw (m 7 jVa)) jV1) (m (-7) whZ)) (v 8)) qpI) wkY) wgh) (v 2)))) (l (q (a (a (a (a (a (a (a (a (k 6) wsQ) jV1) wjH) (v 9)) xgT) jVH) woz) qpt))) (l (q (a (a (a (a (a (a (a (k 9) xVq) zib) wjH) qoz) zNE) jUR) (v 2)))) (l (q (a (a (a (a (a (a (a (a (k 43) (m 17 jVa)) VhU) (m (-16) whZ)) jVA) qHV) (m (-5) wh6)) (m 12 jVG)) jV7))) (l (q (a (a (a (wtS~zay~jVt~whZ~wwG~qQx~jVA~wgh~juo) (v 2)) wpz) qeO))) qHc (l (o (q (xtW~wtB~jVg)) (q (jVm~wps~jVT)))) (l (o (q (qIi~jVi)) (q (jVo~jVh)))) zSb (l (o (q (qw3~wkY)) (q (jVJ~wh6)))) xOP zh8 qzX (l (o (q (zTT~jVK~jVb)) (q (a (a (v 5) jVq) jVO)))) (l (o (q (xtW~wtB~jVg~zO3)) (q (jVm~wps~jVT~zVo)))) (l (o (q (wh9~jVp~jVs)) (q (qgE~jVV)))) (l (o (q (a (a (qIi~jVn~wh6~jVX~jVt) (v 3)) wjH)) (q (jVo~jVZ~wkY~jVm~jV1~jVP~whZ)))) qTi (l (o (q (a (a (a (k 4) jVm) wps) xHj)) (q (wpB~jVX~wtB~xFo)))) (l (o (q (jVR~jVT)) (q (qeG~jVg)))) xRG (l (o (q (jVq~woi)) (q (qp4~wlj)))) zC6 zh9 (l XmO) xMs)
  (d 57 (d 72 (zB6 0x2e8805693ce040b30857e24d034d64982f75868fec48a2b1ae1c2f0cf9db027933e91fe0823f03347f921e831f2e5da6a0809abe4e49388a861a8af3f88ff81024d2031a3fe24d031faf59328101357ec48a10a870c85381cc94ce9ad49e9fccc969f0391d20b717d4c7e2bec20f6af1b55b4b68c06069bfeef0e4438dd8bf933f87f1c7c7e3918acf1375645e5f478f99cbfa854280ad62c28bdc4dc17e74710c4fbfafe1c7e7e1cdd0ac7a395897dd0f1fb3df282a0a02b2c2c145f70737374787c25c82684c7c1bf08bd1f7837c363f26604cd6ca9114f700dd2ada2d76ad8266be697db0b4db345e2adc389823c0e74d6a13d3f9992d3e0723a416e2fa98b395f6107b578daada5b4603034dff7787421c6ec17f87f07f0475b4f81c8f5055c392c48f5a0f1f99eaad2ad2814154197ce8702fa23c788c1fffafe11d1bc3f0e6e8562ae3958a3dd0f1fb3dab556a8280ae197dc1cdcd1e3c3f0ee41342447c37045e8fbcde06c7e4cc4c50c9a1580374ab68b5dab6099af8d23d320c0b4c31a2f156e1c4c0de0482f0ad277c4816610afc49a069ac9305eeb0cdfcae48a2b1ae1c300ce27a477c3831fb015571fb83a6192306770c32f93e9cd9144f1870e1b05fcebed4d89e723e551e9047e2464f1e5383640bdcb282017111ede893a70c82bbe7454f4825a123279e53836417b9650405c44f57495b85a13d79e7c93388bdba341a3f105e69f72687a81b1b1860a72ebcd3af3579db95928d1384f1c28c4a584e04f2d344fc45e1720c89f4991cac0628779888bd277b1027660c1177155c170bc711c449f3f45cc44f5d1e27807bcd0d2d87f4f13a9c036c82c6e0278fb0449b047ca972893c2cac1237407430d823fdf22dc481269018d209849a063f5eb26502027b8fd880260c854386c0fcde7e2d56f4d068fd146c54cfd4cb4e81b1fd3dd96c9142288badebe9369b414e1c4206e17434b535844e18e08a3de211e0ad3f01105b036d6ab4f0f23822fc2d05fb0e700e2b8dc5e3710db0640cc6d0a4eca12e28f312d42a93a0f656829cd20e4153021027f881197cf06cf966d151d023b7076ac6779727aadfac40330af0cc0fc18c31c0650bbc423c07e9f80882d806d3f4f3f27f323822adc786805dbdf968db7ad0d1f453654cfb7ad0fa0d8fd397dada451148b46de8d29a26d0a70c4201e16689f88bc2e41913e93239580c50a931117a4ef6204ecc1822ee2ab82e178e238893e7e8b9889eba3c4f00e27e22f0b90644fa4c8e5603142a49de8bd277b1027660c1177155c170bc711c449f3f45cc44f5d1e280070249) (d 74 (d 103 (zB6 0x41743c56726149a702055728c5cbef83730346d4f5bcfd7b122941b05fc2f1afb44fbf3b44f13c484b682379b82978209978c5a27b16357dd53e7ca1d88b1efe1f0cf217118741244f03463911e2b3930c44440099829460b8d00e438111c545762210627303805e178bf3a89c4e231188471d0c5891618a8ed8b9ea3a770fce88a0bff0c85b910213) (d 75 (zB6 0x2eb33526b42636081ff07e6c9d3c0c0cfddacd41d0c0906e84f46f1051557d3cc47eac06ffd003c23e67888bc227700804f0030c8fc6e0d2300ce4ea6234c15d221332004a1e1d11752b7686e3c20f08fde105b1c7e9a490cae18e29295f7a7e8a1d202f21fb0654e809c73f1f8a645a3e0380e05fe242d42dcce099de6081ec5786d6d2b4860180d2bbe6cf9cd335789a41f613c7f07ce08ff0412363e43ca280bb045da66185fc9d927143803315e2f9d31f9f18645e8f98e098f590a7c6a3d0f244915f3fb2d1439101b0ff141812ce82fc8eda187829e290a4fd4047b9fb8d24a0b62da07d80a72d9a3dcdd11eca59e14fce9528d1f1b16d3f700b31a1c18413995d3e24cd1179b81a069f8c0bce7ee2690c2d8b6948362d9af39ebccaf3dbb1246a45f8db38963dfef5f130d14f06f0d069f981dbbed23238a636aedcda3b65bfc37e49352bbcd06a3ec024a68604c04e4f89fe1121d2702409113f1d01027613e87791668414d89384d67075020080519c6769c93f913f094451e2a8efccd49a98d8204b9e222f089dc0288018647a3706918067275311a610e8332004a1e0e4452c1e0273bb48760c9dda2fbc1f863f3e191c874655890561d79712248d25f68cda1c880c873ec19fd7c23f3c27ae98a19a490b82b96249263d04d350e480b0278aee8f89175bd3781b239b053e9e35833370a6aa7e301604a7ca9f4fde65c7ef4e1d8008c37e7f8f4f86121b411784521e9d450d161e9a30191e9c8b63638d15d153e03e07d1d11d127c5fc8f4d04b30a3c3106a645e04e31) (zB6 0x4c5d6f6c101fa7f8bae87c3067fd8bba1d18246e93d6f20c5aa7e7b17e8b86ffe00705dde5bf291a380808fe03464fcdc35180c7e9ee9693dd5c9e22cd284a1c382de3f1e6d1f3c423e0cbd411a317d6700244acf4e94e50f01696773a1bdb040973d3c2a2323805100d0c8f46e0d2300ce4eba2d4ba1d0664a0943c1c88a583c04f357ea3fcd8fcdf0d93f74dc8d3dc9b2194df0daee548fc3f11a2693cdf678fdb43fc02195f7f9fa63f3e18f6a1d1a152087e7ef2c301070a204022fb460bd343c00e0abb9ccda36380380fdc08e0a906f5b28c6a23be210f0090a7b563a13575a8b60c97a1942f3000009d01fc023004416c0369fa79f93fd98b98038d6e3c3a28f03e04fcae41a04f84c481f3018a0f98103389877b1027618301177155c170bc711c4ae6de440e081b5d1e16635362e027bada9e3fc5898ffc0c0c06fa41d3d8cd41c7e2fae484c0c1a242404be67f3e9e668f1009fec19fdbfd18ffc0c0c06e5d241d3d8cd41c7e2fae484c0c1a242404be67f3e067e668f1089bec5fdefc1fc9c7ff0389bf541e9b41ab41e3f33d7920940a0a8984c0a27a7ced3605f474788e4bdf3dfa38ffe0713793a541e9b41ab41e3f33d7920940a0a8984c0a27a7cec0e7b33a3c4525f75bd99fe3e4f863f3e1831f90eac18162415875e5c489234a9f4fe2bd3439101c92762e733690b56233))) (zB6 0x19dbd744f3e3d5f2326bc160b3e74e27d7abd163c885cfc72fc6e3140a0a55af4e2d772f8e0e02530250273fca396c9f01d15055bec3f2b40f3b3ad59559280a0548347d0be48f1f072a29510413b9dababef15693ce040b1b10359ff1e24d031f97bac1b3adff93ca2b8f0d0c396d7429e48e9e0339585030df43e56039ccd70c0ac70e451eb4f8f839114a07a09ce14cd264082fe0b))) (d 103 (zB6 0x82eb7b81c93860ea500c39fd1164050635fc6bf3c51a6c0b335e350d49afb2860e0293d31d49a1244622e306330e0a1b350a1449afb35f3f541760b8b18464f34028c68806804e23f88fcf14d5c066478884491f635822bb46248130948cb85332c0d6c0203f47d91f3e282d832d957c002a1ef23f88fcfe92c066478884491f635820093c231240810898e4781ad984042447d91f3e2821822688048e60154f38318fe9c5fce217049a63be763b503e84481d213927b4c1109930c64e6103d1008b3e20412131f9e3bf3f64c444261ce24116059890f0d409cb3f22fcf864bd278130264fec801da2093d889331c06109fc728a36922504208967b9e9e4d22013fce88c553be3c576a42f8979fca30212fbb120b1b31870327295a291099d519f431a3191a2f9bd8dac4fc0eb0c453ae0dbdc0e49c307528061cf6ae4e682ce4efbc8cec78f11bced172aa9b44c6a63b288b8a0968c7ac965653c889780e31430220273a1f63df17a003cdcc0a173c9f729cddb84dc27a8c3c0f08cdef190df3ab00f4e38ff197f3f9f227105020f3ae0ee77e64a72e4085c79444b8c129a7106831f323020f3fd71fa09d88171b3b894880b66ffa1ca883401cdd0075ce802a8498251961940e88320121d2cc4197030c3936e3978fbe5d8f3d426cb05a7504f2dd976c2f73f74996366376169afccde5fb17b62f835cc3111e1ce0baf9160632ab530489a0b29741422ef31e47a65bca3c231411f10a20aabb14cd3f1727341686c047787bf1f5b491706f81f5f9a2c08e6140b136292a02a4a0d1bed345e1be90460ca1321252077148cf8dc18b79df7e52b4cdcb03129b45749ec00249a2c2a958422ff377e06a852184d3b88665de93f0f02d0049c894426253f1828149b553609df1a781c904c1a0d9bb8304d0d87e09dfbe0a0039f33f8c2992c009265859719890ca67ef42624743031e70a669320417f0231) (d 72 (d 10 (d 75 (zB6 0x941c6a1e1829c61b61a3816ca78919e036004f0301a9209413904ce1384700e0dc0382390e0ce18e53823c044380706380748649def35358a1bd7cdb11a094daf2d41a9ff205acc3721b1fc738d0e21b56019b71e21b79c56b59d338cd46bf7b53f86dcd09a8ecc0604dec2f3ea6cf509b6c54cde9de2e9ee65f2266f72f3f386d09e6267ee9fbcf848d00a22440238273f3bf9b6a98f3e4380e7d5870dbe4ef85e4f9ce2fa46079fbe3f1970dfc65c352d8faf0e4393ac6be3e50948d88093921f18813ee27f45c8c1035a2c88904e3d03441a0f1a718601f187192b81174947199f49a03d2050a9c9a30eef88a0c17199a01a238f80480d100d209c4fc9e5884c9ca1fa283b1c303205369811028c44b298816467811610979e64fbe8086c502f8391e00514cfa978d478a919b8880ac8b51a7f9d89b17e9c6f6bce85b664bcea3b78a296f7a1a8e600c4343623027d6638098886811009542b073b0502234811a818340b81c284409911a27c1980d0401050b8c174f958f282a995467eb93ca688db717bc706c898c87ef4fef7048e807483daa04642320858c2e03beddaea0e9b04e17311304ec4b0a0cba6703c080384bfb8a019f851808fc41c1a3022310506d20b4808c3e04eaf0118db2071c6620a300f5090a8620926c3c588cfc71926049c0c40312574fb8c93e5121ce7125bb1ec274f6ddc41367b881b6c670459491b15193f7c9025a06d40511cd013527dd0a7a5f929ada1bc341aa6f34061bfd9b4cc7efb06fac39b461953e37e09351f68deda0d47d809691ea13012a4390e00764623818b8e70eefc11ab141c8c45549c302efc9198700f03804247e39bcd43cc14e30cb2c34702d94f1233c06c009e0603526130277e7cd4dc6c365b2d86d1a8edb358d4d2343868ed86d8c064f0601a930e013ea665d6b0a19fafb6c8d0949b5e350d4ff20b5b0da70d9fcb9ed0e437580ccdf1e4367e72b5d9c9e73351b5f3b53f0d9f344d46cc049c90f8d009d85e7d4f9e2136d8a99bd3bc5d9dccbe44cdee5e7e70da13cc8cf9d3f79f091a014448804704ea4f8756e93c0a4901baa4e0525fee686f404d27c5e6e688c7378a773478ba5e204479a7c78bb33724d2373719b9269407b7c5260a487bbbe2ec9a4134c719b0180344243027ba4793e77c8a3932789093d268b09e13d59a6ef916c0c59dd1336f71667ec93c45b227b34464f9def49a4faccfa0a2368082922319813a3c9f3be451c993c4ae934585909eb1d381c8b60631e229336f718e7ec93c45b227b345f3f7acd8e7d0511b40b08dee8fcefe6daa64cf80e039f561c36f93be1799e738be9181e7ef8fc65c37f1970d4b5b3e7c390e4eb1af8f94252362024e487c6304e7e77f36d53267c0746bc386e7279c2f33ce719d2703cfe71f8cb86fe32e1a96ce7c9873758d9c7ca1291b102ba0772d430208b81390e05c29c21cae0470b89724225c08e11d41522fba3ceab26e04097928d086fc1d8ba23d12193262723e9943a43216da1d21c6e9c49ea8fa648610e7139139ce549b00dd28e10bf06c5ae8a12498992292869090ada1a437b5f948a490843388287ef353598e026221a04402550ac1cec1a088d2046a060d02e070a1102644689f0660341004142e305d3e563ca0aa65519fae6729a236dc5ef1c1b226321fbd3fbdc123a01d20f3f3bf9b6a98f3e4380e5ef9561c37d799e438f46079fbe3f1970dfc65c352d8faf0e4393ac6be3e50948d8815d03ee5dff5dfcddcc6e4bbf3772bb9c67ca37c1a1cffd3e5f5f4cbe2ced62f119f647b268754325109c1cffd2f774d79467dffc3fe478f00d47fc4fc9e5884c9ca31d93b1c9edb4c44b298816467811610979e64fbe8086c502f8391e00463ee41) (d 14 (zB6 0x251aae8f15234701015916a34ff3b1362fd38ded79d0b6cc979d4774f1452def4351cc0188686c4704e8119090801630b80efa76ba83a6c1385cc44c13d92c65d3381e0401b2c7d4d6ba638098888801009542b073b0502234811a818340b81c284409a11227c1980d0401050b99c09912200b30b03bb0a2a8135069a0b838a2209da769981c10068abeeb0bcfa9f3c425d35533eba7a8f44cdee5e7e70da13cc8cf9d3f79f091a03a54f01850113a004cc16011d82855011b81a320901c214208ed1da3180e0401d29fba3f3bf9b6a9933e0380e5ef9561c37d793e438f46079fbe3f1970dfc65c352d6cf9f0e4393ac6be3e50948d88161039f9afe36ca9a1f00ed9c578386fd789f54e03cff39e3170dfe3170ca5b3cfa076ac5673941291d880a0aff5079a922061518860d0a1904e4820c80a41c56fad74c70131111002012a8560e760d044690235030681703850881342244f83301a08020a1733813224401661607761a55026a0d341707144413b4ed33038200d157dd6179f53e7884ba6aa67d76751e899bdcbcfce1b4279919f3a7ef3e1234074a9e030a02274009982c023b068aa02370346412038428411da3b46301c0803a53f745353f3a7e6f1a1aadf2610377e6f2a73a6451a7edfa379a837229c6f7ea3a6c5db0df6c0c8fa026a975353f2d3f3786b3ec9bc6cfcde54f4a61a7efbbb46a6c689e6f8553176c3ed980c8ed011947dd0886bf8ef2a69bc0d81b56e234109bf3666c8690d522e1baa13915109939bb7b0b2368c05373440891e280aaa1c4435fc779534de06da989b0426fcda78d522e29aa13915109939b3f798b3f602a99a20448f1404d4fe21) (zB6 0x1a1bd29e57483fcedbf6c8fe0afd107be83f041e083cf107875065c269b1d3883c8e5d9466ca7e472e4d388f2a90bcdf2b15883d11fb1c7f711c293e125d1c7ac0b11a90187244842027f06a180c67e8e73f6cebfa7325e90d47a73e4e65d736d68271d1dd59d68eb03a9fe5c1880c40c78abc31e09c789c74f776e61fc75933ac3ade0ce4cbfb97262131118e0c72e3180d51224234138ffc6ffdbfd7e3cb1e7fcfc9e6fb057e4d38e8701a9c98c7140a0ec0a73b057e2be98a7dcdfc3931c2ff1f225e18ea8544e874d85189118dc09c47e3f37e84fb81266d819f3ea8520336a3c387324d18f9124c578931160468af2ecc446ee3179d55bebb9fb77c1cfa2b6dab7a2b60ada6456206468b4e2b60b32885365560b1f7c991c646c757ddaf22c789582c365c2ff0b2d4350d53f7016724443a8271cfafcfb6fae4db9ef239262a80216869f901960826ce3031ef942e42d5d3e6f9f7cf218fc406243bf4194422114f3817db7c97fd1e7ffa7fea7e27754ff89f893ff44439625d7cfb39f930413eddf02eb83d01e868e3cb2e5a51d016bf3f49f83bfc0fc4e5e8bae4f427a4f5180624d108f809fd36af7f6d3f86f060e4d1f09f06f466f60ef44f6c63e63ce6c8f04f0808664ef8ef46a68d1f7e64e629f8ef84f4848ac5e6cf57aaf095fd63f9f98fccad92be65612b41193440b0e9e771959164476c5e782912c3a28da160a0c46a97958aedd53d86a035238500646be5bf8fdfce3dcf7d3df47bc7a849e8e7ef27295cd967070c0607a4f927cf10f7bf78f76e782dd26f0e58662ab57bcc7f71fcfc6cc7ce30c682ca281d79e9c7191d126c7de0d13ae8d9a1c2ac48a63fdf8c5f3adec4408a3860154ef96fe3f7edaff87b9efa7be8f78c4d893ddd5de4d2b9b2ce6e180c0f49f24f9e21ef7d72fede3db178b9e0b749bdb96198c0d3c7ff1c9fe27e9330cc4f84c672fced0b4453d4d1327409623e053db4921051a1659d344c077a5c853b0000470405a68f447880af56a795e12bf58fe35918f99564af32a12a8224d005869e7632a45823ac7978b0d161a0500500b53ca8aeda71478a6cff4ae889f4f78f8be11e30e312646689e224194e24ce00a4d3cbc5948b045d8c2f149a2934f0b1fc48fe2456ad3ea3c5966f2527c3d355f7f93e86e040d11e09e06e45a00ee65ace4508148e254ee8ee597d1efe52429e8eea5dc4952e31549fcbfbcfe799bf268e43917bfe3c9a8737605e50a1ee9d3c22f9e8ccf833604e9a17b4cc4844ebbe9afecefd35f13bea74cacd3bc4e893ba5d3c802fb3f6d1a2d633a4ac00eda21f6a5f68bee78991afc79d26b19d083f5925f6ee34b2ff1e988f1978bfc21e9133e3513d2260cb7c508a4dbd38cb2f2a15cdaab2f2ea4e527160b0ba389eb97f6f1f48bc5ab889d7bb19593d19b78aff6bfcf15f95f915e057c4906f066e7dc457af8ad8dfe3368be9683c7e2e4affbc5796de861e70391da02ab1fbee7d79bf389b3e64e7827d1360737fc0b9cf721ced159b266d9738afa30f3f2926e7d13f789b599c30db484a3180a2921d18413dd0e7d79bf389b3e644fa73c1360737fc0b9ce321ced159b266d9738afa30f3f291e27c39e79cf9c39930cce186da42518c051490f8d009e4a4e60bbf8f77e2eccccd77c5da3da81c59bb5ff15b2bb22d00b6fb0bb538b471681801803503d7eed2ec233d7795dbb8b6c5fbb53a228c78724bfcbdfa25f9d19e8abc17b8acba33c18782f73caae986943d3b84dc932ce12908b3636730973d3c7a79d99aafa8cf7f0a96708f283d85d861c90f8ec09fd151f83e7b396e240955625891224049d02ac98a4f5e7af94245dc3461e31edbfbdf9effbf63cf92fe25f7d8f3de9b5093d0ecd292e6cb381c180607a4f927ceec17f3dfa97ef96179b649bc1c982613e30147244237827ffc11f11f9e725fd2fe223c3423d44ba511f8f90527f3e78449ac073636cfcbd2a95e23d11f5a25c15fbb155839ff3ff79be9be7c79cbc1befc7fc9f412e88efac7c9941cd8be08e2020792f12f3a83c1fe9bf5fc8c789f08ea198b6bffd9e267c7c05e84efc4d3ce67d0c6c4c4c4c958d4e7350e64cb3d1cc4d5722c4cd8191f40485eee7ae7d79bf389b3e6937a26c0e6ff81739ee439da2b364cdb2e715f461e7e524ce7a9bef136b33861b69094630145243a3082720ba4f3ee51d626bc50a3e4ac9d5109d9a758bd396bd3a97723298ecb3b0dd77c92efebbeb590d0326bbc5d12efad15d5a2046ddd22c015105abaa82f3875fba974233a216105822e2ebb8a6b9ef2872052230d81180670c8c918834306a2316ae6346178920a81e0338375be5dfc87d0d746832477c10f02ec8ede142ca9c22308a882d42a82f38e677dfc2908467442c20b045c42ee2a2d71fe04f01967b90a5b))) (d 14 (zB6 0x795d0c6a4a47fed31d1fd8e419747e4711c7c72b3d2461137f79f6638fa21e9404f2b8b3d403c89c44d826d0238e7e38f783d67a80a04f040ccfdd1ffb4c747f639065d1f91c471f1cacf491844dfde4ebb1c7d10f4a02795c59ea01e44e226c136811c73f1c7bc1eb3d405027820677eedff7d1a9f937ada37c6c367b1539d83ee7ec768d1a261c29cd0df70a71f664b1f6872da50529cd0689e5302b3ef16fe3edf9b660cd6f8b616ced8b97262c17b4f4de6d9ed026e78a5c70e5cf132f6a194c09804ccf91f247b63fb697c9cb9e267199f38c5e7445daeaff3ee72f67c3cd1fdf1e36671c12d3b9f464c7cc5c961bd1dc0000972e87e7d09e33b115efd9df6efdf4f8788f1b84dc69f2e84a4c8c1351fa0a4e21737b61f7a84d4c43e8071121d11413f65f777dffd7c9b97df46e6f7ca986f4ede30c98d8372ec5f7cbb0f6f5324dcb948a75beacace1837266eb7cbb1d12b47cdc0bcf5c7ba85f7dfdd1f623c648fa23a5de580539de7a804e6cdb1e5c53aa6e6663d5fce247baa9eec4779f7afffc9be48a83f72834ecd1e0120780333903d9324e1a8fef465126481c821390103244224827199ffdedf4ffa02200a9f6e8f68a425f38951c214a76b66908f16c0d691925f3891923e14933264e1499e6bdbb73da4d0a9affcce246491929cc980d5921e1f413f0773efff7cb73e6fc6e6d17bbc6f4fbc1f74db86e7b1745ef61fbd1335b97520a7ce6fcf564fbaedd22f7b1346da3edc0baf1c7b536a7fe4beb8fa44f071b05e497a1c609fe60e069841e9e22c93f607c06b290bf827651a0f110ca1535523c25809789d94289f402866a7c6b04fb85af09d778cf05254c979952adc94816bbbc510532f96b418548944886378943a645054a3e1a6871a00db78941284f520303bfde3fc1495325e654ab7252c92cfd0a69e5aed305225122184964a1d32282a51f0d347ebe340eb24b2504a27a90169dbcd35dfdedc8eb93caff203400805ed92e40d76a550cc510c7c4f8243aeccc68284125ca550c92e3c7c897531f0f6d438f601ec6c8060ff82a86497092e27a5d01f9d7c8a03ba1222e818e9f52523f5f2dea3f98e20d11f98ecd7c96b044cfcb79f6bd41e8a04cae1af940644d4c1828f06ea1e38fdaf9402809f0405c73e8fd7cb7a8fe63883447e63b35f25ac1133f2de533dea0f45026570d7ca03226a60c14783750f1c7ed7ca01404f8202eb9f3fbf768fc93a1767e7b139a0b73da112390fc139c6b706e2d969decba42a27387278d8119cbea6f6b231c00a311c21c00733109505449c28e00e08aa5b03108a9d4149b0a88ac9c2014b108ae090e3e53e7811a13f014260cfc3cbc0c2093856206c158b4bfa175ac4301468a5c3a04e608e3e91fe08d97498c7f93e5f86409bf15a03d826b4be76ad0661ab87734e3e93b93e09b2ed0be7e5d865135e1b50f5e146bd5f3f5ef636a661bb7fa237) (zB6 0x2f3a22ef6a753f07d3f458794161e00c727a426686b80f225a623d1573042386527d984e173458f2827e063a7a426698d7225a61e7bd3fcc111c3092e9e9d3ce48eb1e5ea853e414db4ea889d8f3b2cba9cea6a9c5fba93b9deb761ec8fba31e5bd7432fa7f8f3f21e489b46447c32f044c653ca6e0149a7af1ca4b04bb2abca4d24b42c0581714628d08fbca3f2266d5a2b71e31487d4cc27f0bee7e266334f89a3bc0b66eaf3348b52e1700038cb692242ba00b3cd260efb7170f05a7e1013a3feb12f65d82f0273000124b912a4c474f8683082463bc47445c04225e05ca412971d38851df8b4bc040ff7cd049f3e4c791a24fb268d440aed3b3eae24c78e92b3e7613c278f15dc3fb7e7c830f24fc72664c49a103aa08eca799f29e8c310487c7104f87e988deda029b37c19b6262688c31a3a3fd9a058062319a234ad26b7ed06f284088a774ee2519f73cf37d35078d1f48be909cf37a84fa4273468d33eb4cffdce8c1cd0ac3ed06c7cc1c698420420f4cfcbb37e125e13ef9cc7e7cd69d769942184942231e637bd9f99f09d098493c89c7817cace12d04c5c229afcd17cb1c4fbe265dd49a45153f010a33b9a375a9e5b50fdf78d4e47d9b4cb2bc10f16842709a406dcf3c6123847640f1b68e363986b79c27f6a4ac18868e2845fd833fcef9d13f3c209609818e9e9099a635c896989ea249fe6088e19457a380e3e4a7c45cfde4da38a195a53dfde5d486e43134ce14f148603d95cecad6569ef465d1b2714629eb0662ac4f94e88bd9e045feddffcf3f8c5ec8bf98bcddf10dc9170283fba2e88b9bb6222808a6507a2d450280ab005245019dfe517fbf17945e333a08a25009408e1aa343a3b827d4d0dc7df25c6faaf3a63bc078a92368dc0689b1161f4df061122f62a0d26006c46a1db045c8d3c25857d7a78d40ec45c8d6717e23befbbea7ce98ef01e2a48da3701a26c4587d37c18448bbf8a4349801b11a876c117234f09615f5e23cfc6a11622e46b38c111fef77a7d23bf81c542351b018b70143e4c0465344a77b80c2688c876818463c0b05f5d9f73ba1befc61199c5687f4feefd3d80d0f8d39459b788d98b8539a281959a73f6f529037130426714e26066573ccac995a5f16f5f1b445154e260ce31437de177f5dfa7dd99992ef9bb23ab81c59fa188ba17885b6db1c5a39b41c03c03a40e8fbb18cf5dec0e20e471519fdd96e88bbdd9b987307efbf2f6169f45a2646adfe56f1d211b6b81c88a342a04fa5a9ac2bf68fdac53457cd69fc8ae8991e498862388a9f82e0000c7c96cc10848afdfac60fab88cce25c2fe2d0d816f3bf54ff0601a229fe2d7d5af83736df23738f3e6f3a73edf053f4b6a6e0de7f4e15c15c3cdea043e4a3d245dbe7cb68a7f1f7d7d3957149149230c492221f813df0b7dfcfe674b4cb143c5e3684247dc480db9e78c24708ec81e36d1c6c730ce7f37afda92b0621a389f0bfb8b9eb9f4d1a7f53f82e4fc9f854e8b93c5ca6174382e118b9483c66c229809091e7063da78573eabe173aa9df221729c78edb0526a6a8c28a48907404e43d5befe7f33a5a6592de6d0848fb8901b73cf1848e11d903c6da38d8e619ade56fbf6a4ac18868e2842f4443850848108a04884da184e8e06e13cec14218ce9213c702107cfe51cf2b3f1347104b2ece2600e760e206973d2ca5cf5f312f4e29c419c3b82ef1e5d97a43d2263e3513d2260cb3fc05269ef232eb0ae36aacda93925c582c2e633189c4f5e44db5715b8e2b40f177f5dfa7dd99992ef9bb23ab81c59fa18ada17885b6db1c5a39b41c03c03a40e8fbb18cf5dec0e20e471519fddccd57c6abe75e8590368f355e6aa8cb828418d5d669a8070d37a89ad500e2eb3889a9d493249d11f1759a648f20c7390634831e7aa93d547883b9759a64b30e5121d20813ea14fa7f29f0a7b71e6fadaa4b96a30eb469bef266bee3477c372d93edc68d6c7b0f30fb9be9a9ed28b2d9f68d6d98b701cdbbe6ea63de468d21cdb93ba79b8ba2839313572e4c3dce7735cd37af1939dae4ccc447fe59))) (d 110 (uBS 0x895e543055) (d 93 (d 106 (d 15 (d 78 xEU (uBd 0x211719f5121cf)) xar) (d 3 (zB6 0x3a22c9700e687514fc53f9e9477f837e7799736fe3789bfd4c1039ded0cf794d06ec85c6f540e9038a28e997f7a6f3e85bd5e898b2a1f7f8dff3d28eff5bccb9b7f1bc4df937f2982073bda19ef29a0dd90b8dea81d2071451d30eff9fbd379f42deaf44c5c9fe29c431983bfce45ec5f93e3efc8b3e8be458f772e45eefab6f3164dcec06f0a63f7cec0f22f910d6f2e42637a3bf6dbd378f22f1bcdef9d825e6d01f6f016824443d02796631c49f827e35f84643d278132fed3c49a77233e7b88702629c4a21b704c0301b39e53d0d99b4f93e7fa273f2626c4db1b0364324f7965fd30f8f87c1f1367fbc0d96102eadc5dbcce6be96734b5c0d16e0a41b9bb72dcdb95a38a688efb3efd850d93b72dc510a24719677ed755f47cfa3e5a47b10f1947d1111f2029a7098a4100d9acd94e29a62657898a7a19808139ef34f61fdf57a7f2fefe3c89d34479ff7f0faae6dee632b1f4f95bdca08eccac6418690bb485d8030c679637bb1426389c2e0186284c6d958d4f8ab73637cd8577fbf2ff744f2f7e0c3142633cd81e6c2387b4d1114609f0bf88bc8d5f8b19e8beb98be08dbcfc332d64f87cfc3246ec8d4f22f445e08bc6138d931ff684b3d7fb346a698f6b3a66fa62ba2f6213f19ca7fb1e983d311c396687c8604f64e9f83c7ebfc1a47d089f4702280c74972336a4f15259c518a40491952326b945a9521e4688d7ba7b6ae6c0c9852b52a4cc629bef7888078ace13a389f1abc937580286d5c0d5449d03d40efe820b4538adf8eb7dd08eaa3ba7c4a1610b7c6ebbf418a23dc8866f4b7cdfcfd0b2086bc0b5b1b22e3b42d3b46407e6d6381b46d80b7cfd8c745d1bc82a00308d0f89409f323ed9bd378236103d1e08e71fc57e274789ca99607f0fd4582dd1ed86d6bc57a9b20976020648744e04e336e4c0fe50e19ff068516dcb9319e1c519cb1ee6c371cbba74e023047dd6744f8d3b9f09d09cf90124243c2b827ba31bd983f36fd7e63e7cc9cbc3d7e1e0c4f201e8f0bc5dd0cf9b1eafb19c8458c5f01ecd73fc93afc39f87e1c857de2ede04bb15c38fb0ae1c3030fcbd033908ecf915f0be889c7071833019a14267dd96fe8ff8effa39ffc0e5f0399c6a277c87d0b6a1f477830bd50f2f058ac2a55141c57ec9fefa1c91f0707a142e11516e63e617fbdbf1f1bf8d9f37c6c7ae5c8b9b4ed96c9a6926d86cd21b2d822e22da4a8692e5fced8fdc363db4d9a499a371493500c32fc53111f811f8c5f852415023e1190d7e07dcd614683a7447f23a708c518c76179846b5803ef0f88434d65f74f91afc8e7e8ceb05658c118830e68847604ef76baaf34f64a3f77f0a728b23714522946f01b20f5450a07b575a0376ed0a75a00a71a00308fb7f53d181840114c0a009f0fd1d72ecd20847ce28ff0017764fcb9c9741077c6d89978600632decb5fd1fa2d1130cc8f089ea4889a14a782c036a08ad25488c231fb5f88fbe7922de300498d0c09609e128085018d078740f95fbd79965197c65f6b41966c2e265e465a1975805fcfee98aef7626624f8bfa2ff9e32ccc7470e3c28a6a544d04e5f1fa3a4108f9c54c5c02e7db9b247c6cbc5d041df1b663c5e1801ab87ba4d) (zB6 0x6f496b0d3f682f469c8399a9b4f81a74f2e3470f31740792b628fc5c68b1c30326c068b49ed3e8f3df0ec2c80594d4c0b209ef3a91fabf8b22f9898c91e62111f900a69e11892040c6bc5345326132be22b34f4398042aff1fb1f8b4898c91e62111f900a69e11892040c6bc5345326130fe3edf1159a7a1cc021d7fec9420a4780bc8ebc906002d153e1418290402a9327f14c4144e505e96e50ce0d9d0e941b14e2f6b4ea0728870c51a96168138e774b66061bfc7bf9b8f2c7b7e6e8fd0b5b73864997f401b3e5fc67a678b5cb58710cd84c95fb93dc53f10e1be97ede633472640bd5dfc07c3e473812589448e00a180a45979e16008051180182badeefe3a7ec10ccd3f0998664f84d3b3ac2d127ef28993804b22e09fb695a00002603fa68981df49fae010202ad67107207e0c20d1c11eb7011db062af9f1f85241244450fd17020518503409f0e8fe5a05347f2cce0270c06122da2cd64614c2c4c6d10cba5a9713c0111fb1dc41aafe7feb614f37d69f378d431ea74a66cfa2df228d3787186bec34ec183479999bfb61d664d024d4fc3bf6e8fa672628d994a37e0cf051c6304a7bda31e6d929894ad1e66633db0debd78bbee6260d014524302982714d6d3f67f61b41a73c8aa6d3e069d3cb8d1c3cc091cf04b628fc5c68b8c180c9986769f479ef87309900b31a9715c13cd775fbf97e7d04b6934bc0971de05acba7ad1c9bc5aa32494d829574bedc9c75f648a5182c02809551ef3a883ccbf4df85ba5fc896c0f497912c19e7e0882be5047269a09c8479f3c57a2bc0264f8964f3871402426a6c5704e7de6d7e93fb42027f13a01213f09c3e91eca3946e22de8e09b632bd64ac80802262156bf09fa3b94388222016735362f027adfcff3f0ddc8d70257d1cfe54f30bc9bb0e0c14f02b7c8dcd7391d5822b7d1c626bb30bfae72b9c03b01dcc3b33f06c370cde870ec87701be9fe80a47c3be7098d23ea9132d4d48f1488948f933031a65227f0a94e214b14578c6946d5d2804a063bda9149541ed751eb1402502140250086a80ce8e809f8b30fc647e0cf93bf257e048d9d348f024687b150f76641c5f9999e2a1464a4c9ce182aea1fb38b6ba8ed0460a4e19c06405fa6e3037f71818f2bfcd7f1b98e66fc6e443f0f79e67d90f178c6499a3f2e03863dd16b7fcabdff243e0bf2a7dfb83c8b88e2f52f1bef005192fcbfe1a6131bc34857de4f23d8ae162d63eca8147e217ec060aee7915e5c4a77ea180c1203010929a1f17413a3a85644014e442b02149fa22eb2bfd9bbd15f20c6626afe057e792fc70db01e701b49587bf12fa25102099880cbeaff1e0fe7980ca22980594d0c8b609f3252f0705dfc7bbf1766666bbe2ed1ed40e2cddaff8519dd916805b7d85da9c5a38b40c00c01a81ebf76976119ebbcaeddc5b62fd5af11e9c9f23d8878d23d8888fc814cfecbcc43c80e36a3362e53364a79e26282b676221d78fdf330b41671101252f16033fb131134016218f5322114044fef13ff300047101068f977e2efd86a5d99992ef9bb2bb557038b3facf142f4bc42d88bf1c5a38b4f163fdd8c67ae84789945ef329fe3fe3f20491fdf5e5c8115f75b6e88b8cdb22c45647a0f17fe57f0bf74282408143e588304d104402a90116c12a0e3f98d4256443f197f0533059d3c0a659765cb65c51e052739722388d58d1f9724aa10ea0397debe72ec5f4f0700391c3a01893438348277243))) (d 121 quS (d 111 xEI (uCK 0x11f4f779fdc626334788844e264029a78462481031af14d11c984c451291e23f88acd550e60))))))))
  ⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨⟨r7,r8⟩,⟨r9,r10⟩⟩,⟨⟨r11,r12⟩,⟨r13,r14⟩⟩⟩⟩,⟨⟨⟨r15,⟨r16,r17⟩⟩,⟨⟨r18,r19⟩,⟨r20,r21⟩⟩⟩,⟨⟨⟨r22,r23⟩,⟨r24,r25⟩⟩,⟨⟨r26,r27⟩,⟨r28,r29⟩⟩⟩⟩⟩,⟨⟨⟨⟨r30,⟨r31,r32⟩⟩,⟨⟨r33,r34⟩,⟨r35,r36⟩⟩⟩,⟨⟨⟨r37,r38⟩,⟨r39,r40⟩⟩,⟨⟨r41,r42⟩,⟨r43,r44⟩⟩⟩⟩,⟨⟨⟨⟨r45,r46⟩,⟨r47,r48⟩⟩,⟨⟨r49,r50⟩,⟨r51,r52⟩⟩⟩,⟨⟨⟨r53,r54⟩,⟨r55,r56⟩⟩,⟨⟨r57,r58⟩,⟨r59,r60⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r61,⟨r62,r63⟩⟩,⟨⟨r64,r65⟩,⟨r66,r67⟩⟩⟩,⟨⟨⟨r68,r69⟩,⟨r70,r71⟩⟩,⟨⟨r72,r73⟩,⟨r74,r75⟩⟩⟩⟩,⟨⟨⟨⟨r76,r77⟩,⟨r78,r79⟩⟩,⟨⟨r80,r81⟩,⟨r82,r83⟩⟩⟩,⟨⟨⟨r84,r85⟩,⟨r86,r87⟩⟩,⟨⟨r88,r89⟩,⟨r90,r91⟩⟩⟩⟩⟩,⟨⟨⟨⟨r92,⟨r93,r94⟩⟩,⟨⟨r95,r96⟩,⟨r97,r98⟩⟩⟩,⟨⟨⟨r99,r100⟩,⟨r101,r102⟩⟩,⟨⟨r103,r104⟩,⟨r105,r106⟩⟩⟩⟩,⟨⟨⟨⟨r107,r108⟩,⟨r109,r110⟩⟩,⟨⟨r111,r112⟩,⟨r113,r114⟩⟩⟩,⟨⟨⟨r115,r116⟩,⟨r117,r118⟩⟩,⟨⟨r119,r120⟩,⟨r121,r122⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBcH {zF zH zQ zR zT zU zX zY zZz za zb zd ze zfee zg zg1 zh zi zk zl zm zo zpi zs zth zw zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:zmo za zh zo zy)
 (r8:wsP zth zo zg)
 (r9:(zm>=0))
 (r10:zoz zm zth)
 (r11:zor zm zi zk)
 (r12:zvc zl zm zth zi)
 (r13:(zy>=0))
 (r14:(zy<=1))
 (r17:(zzd>=0))
 (r18:zmx zo zd zF)
 (r19:wsP zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))
 (r21:zFV zm zth zi za zR)
 (r22:zrv zo zg za zR zth zm zQ)
 (r23:zlZ zpi za zi zm ze zh)
 (r24:wlq zpi zT)
 (r25:((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\((4*zs)<=(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))))
 (r28:(zg>=0))
 (r30:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))
 (r32:(zs>=0))
 (r37:zHk zT zk zi)
 (r38:qbi zpi ze zR)
 (r40:zTW zo zg za zR zth zm ze zi zQ)
 (r44:zA8 zX zk zH za zR)
 (r45:zBK zY zo zg zl za zR)
 (r46:ztz zU zo zg zT za zR)
 (r47:zuJ zZz zo zg zyy za zR)
 (r48:zr4 zX zY)
 (r49:zqB zU zZz zY)
 (r54:wkM zg1 zzd)
 (r55:(zg=zg1))
 (r56:(zy=zF))
 (r57:(zl<=((2*zs)-zo)))
 (r59:((zs>0)->(zl=((2*zs)-zo))))
 (r60:(zyy=zzd))
 (r61:(((((((((15*zk)-(20*zs))+(3*za))+(6*zd))+(2*zo))-(za%2))+(50*zi))-(2*zb))>=0))
 (r62:(((zR-zT)%8)=0))
 (r63:(((zg-zyy)%4)=0))
 (r64:((zX%4)=0))
 (r65:((zY%4)=0))
 (r67:((zZz%4)=0))
 (r68:(((zg-zyy)-((zg-zyy)%8))<=zw))
 (r69:(((-(((zX/4)+(zU/4))%2))<=zfee)\/((((zZz/4)-(zY/4))-(((zR-zT)/4)%2))<=zfee)))
 (r70:((((-((zX/4)%2))-(zY/4))<=zfee)\/((((zZz/4)-(zY/4))-(((zg-zyy)/4)%2))<=zfee)))
 (r71:((((-((zY/4)%2))-(zX/4))<=zfee)\/((((zZz/4)-(zY/4))-(((zg-zyy)/4)%2))<=zfee)))
 (r74:(((((((((((((17*zk)-zl)-(20*zs))+(5*za))+(10*zd))-(3*zo))-(3*(za%2)))+(56*zi))-(8*zb))+zyy)+(2*zR))+(4*zH))>=0))
 (r75:((((((((((9*zk)-zl)-(10*zs))+(2*za))+(4*zd))-zo)-(3*(za%2)))+(31*zi))+(3*zH))>=0))
 (r80:((((((((((((7*zk)-zl)-(7*zs))+(2*za))+(3*zd))-zo)-(za%2))+(23*zi))-(8*zb))+zH)+zR)>=0))
 (r84:((((((((((2*zk)-(1*zl))-(1*zs))+(1*zd))+(6*zi))+(2*zyy))-(1*zR))+(1*zw))+(4*zfee))>=0))
 (r85:(((((((((((4*zk)-(2*zl))-(1*zs))+(2*za))-(3*zd))-(5*(za%2)))+(17*zi))-(8*zb))+(1*zR))+(1*zH))>=0))
 (r90:((((((((((((17*zk)-(3*zl))-(16*zs))+(5*za))+(10*zd))-(5*zo))-(6*(za%2)))+(59*zi))-(16*zb))+(2*zR))+(7*zH))>=0))
 :0<=(((((((((((0+(2*zk))+((-1)*zl))+((-1)*zs))+((-4)*zd))+(2*zo))+(1*(za%2)))+(5*zi))+(2*zyy))+((-1)*zR))+(1*zw))+(4*zfee)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(min (zdq0) (zth-zm))
  let zmx3:ℤ:=(max (0) (zth-zdq0-za))
  let zdq4:ℤ:=((1+zmx3)/2)
  let zmx5:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let zmx6:ℤ:=(max (za+3*0) (zmx5))
  let zmx7:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx8:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zmx11:ℤ:=(max (0) (zth-zdq0-za-0+0))
  let zdq12:ℤ:=((1+zmx11)/2)
  let zdq13:ℤ:=((za)/2)
  let zdq14:ℤ:=((zR-zT)/8)
  let zdq15:ℤ:=((zg-zyy)/4)
  let zdq16:ℤ:=((zX)/4)
  let zdq17:ℤ:=((zY)/4)
  let zdq18:ℤ:=((zZz)/4)
  let zdq19:ℤ:=((zg-zyy)/8)
  let zdq20:ℤ:=((zU)/4)
  let zdq21:ℤ:=((zdq16+zdq20)/2)
  let zdq22:ℤ:=((zR-zT)/4)
  let zdq23:ℤ:=((zdq22)/2)
  let zdq24:ℤ:=((zdq16)/2)
  let zdq25:ℤ:=((zdq15)/2)
  let zdq26:ℤ:=((zdq17)/2)
  exact uCjM (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq12) (x12:=zdq13) (x13:=zdq14) (x14:=zdq15) (x15:=zdq16) (x16:=zdq17) (x17:=zdq18) (x18:=zdq19) (x19:=zdq20) (x20:=zdq21) (x21:=zdq22) (x22:=zdq23) (x23:=zdq24) (x24:=zdq25) (x25:=zdq26) (x26:=zdq4) (x27:=zfee) (x28:=zg) (x29:=zg1) (x30:=zh) (x31:=zk) (x32:=zl) (x33:=zm) (x34:=zmx1) (x35:=zmx11) (x36:=zmx2) (x37:=zmx3) (x38:=zmx5) (x39:=zmx6) (x40:=zmx7) (x41:=zmx8) (x42:=zo) (x43:=zpi) (x44:=zs) (x45:=zth) (x46:=zw) (x47:=zy) (x48:=zyy) (x49:=zzd)
   wn2
   om5
   wqp
   wri
   wlh
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zas
   zjt
   zaL
   zAh
   zkI
   zaD
   wst
   woX
   wug
   wuf
   zdj
   xzH
   qxH
   qt8
   (by clear * -;omega)
   om2
   wpE
   wzY
   wn4
   wn4
   wn4
   wpE
   zil
   qaa
   wzY
   zpE
   zyg
   zjn
   zyM
   zaA
   zyg
   zjn
   zyM
   zaA
   r5
   (wnt r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (ws1 r12)
   r13
   r17
   (om9 r18)
   (om1 r19)
   (wxU r20)
   (zkD r21)
   (wjR r22)
   (zCm r23)
   (wz1 r23)
   (wjo r24)
   (woW r25)
   (zgC r25)
   r28
   r32
   (wyN r37)
   (zEO r38)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (zca r47)
   (wvG r48)
   (wwh r48)
   (wsB r48)
   (wsd r49)
   (zkS r49)
   (wnT r49)
   (wpK r54)
   (wjl r55)
   (wjI r55)
   (wjl r56)
   (wjI r56)
   (zk6 r57)
   (zgB r59)
   (wjl r60)
   (wjI r60)
   (zht r61)
   (wsy r62)
   (zg0 r63)
   (wpc r64)
   (wpc r65)
   (wpc r67)
   (zt1 r68)
   (qny r69)
   (qc7 r70)
   (xCB r71)
   (by clear*-r74;omega)
   (by clear*-r80;omega)
   (jtz r84)
   (by clear*-r85;omega)
   (by clear*-no;omega)
   qJr
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   zLK
   (by clear * -;omega)
   (by clear * -;omega)
   wy4
   wjV
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   wsv
   (by clear * -;omega)
   zA9
   jmE
   zk7
   qHF
   (by clear * -;omega)
   jau
   xxY
   zcE
   zBX
   wxS
   jyM
   (by clear * -;omega)
   zdw
   xnX
   (by clear * -;omega)
   xJK
   xG6
   (by clear * -;omega)
   (by clear * -;omega)
   zPi
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(min (zdq0) (zth-zm))
  let zmx3:ℤ:=(max (0) (zth-zdq0-za))
  let zdq4:ℤ:=((1+zmx3)/2)
  let zmx5:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx6:ℤ:=(max (za+3*0) (zmx5))
  let zmx7:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx10:ℤ:=(if 0<zg1 then 1 else 0)
  let zdq13:ℤ:=((za)/2)
  let zdq14:ℤ:=((zR-zT)/8)
  let zdq15:ℤ:=((zg-zyy)/4)
  let zdq16:ℤ:=((zX)/4)
  let zdq17:ℤ:=((zY)/4)
  let zdq18:ℤ:=((zZz)/4)
  let zdq19:ℤ:=((zg-zyy)/8)
  let zdq20:ℤ:=((zU)/4)
  let zdq21:ℤ:=((zdq16+zdq20)/2)
  let zdq22:ℤ:=((zR-zT)/4)
  let zdq23:ℤ:=((zdq22)/2)
  let zdq25:ℤ:=((zdq15)/2)
  let zdq26:ℤ:=((zdq17)/2)
  exact uCjN (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq13) (x12:=zdq14) (x13:=zdq15) (x14:=zdq16) (x15:=zdq17) (x16:=zdq18) (x17:=zdq19) (x18:=zdq20) (x19:=zdq21) (x20:=zdq22) (x21:=zdq23) (x22:=zdq25) (x23:=zdq26) (x24:=zdq4) (x25:=zfee) (x26:=zg) (x27:=zg1) (x28:=zh) (x29:=zk) (x30:=zl) (x31:=zm) (x32:=zmx1) (x33:=zmx10) (x34:=zmx2) (x35:=zmx3) (x36:=zmx5) (x37:=zmx6) (x38:=zmx7) (x39:=zo) (x40:=zpi) (x41:=zs) (x42:=zth) (x43:=zw) (x44:=zy) (x45:=zyy) (x46:=zzd)
   wn2
   om5
   wri
   wlh
   wvW
   wuv
   wrq
   wjO
   wjP
   zha
   zki
   zdr
   wrT
   wqV
   zde
   woX
   wrx
   om2
   wpE
   wzY
   wn4
   wn4
   wpE
   zil
   wn4
   wsU
   qYL
   qaa
   wzY
   zpE
   zjn
   zyg
   zjn
   zyM
   zaA
   r5
   (wnt r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (ws1 r12)
   r13
   r17
   (om9 r18)
   (om1 r19)
   (wxU r20)
   (zkD r21)
   (wjR r22)
   (zd7 r23)
   (wjo r24)
   (woW r25)
   r28
   (zdl r30)
   r32
   (wyN r37)
   (wzt r38)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (wvG r48)
   (wwh r48)
   (wpK r54)
   (wjI r55)
   (wjI r56)
   (zk6 r57)
   (zgB r59)
   (wjl r60)
   (wjI r60)
   (wsy r62)
   (zg0 r63)
   (wpc r64)
   (wpc r65)
   (wpc r67)
   (zt1 r68)
   (qny r69)
   (xCB r71)
   (by clear*-r74;omega)
   (by clear*-r75;omega)
   (jtz r84)
   (by clear*-r85;omega)
   (by clear*-r90;omega)
   (by clear*-no;omega)
   qJr
   (by clear * -;omega)
   xF1
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   qFE
   (by clear * -;omega)
   wsv
   xJK
   (by clear * -;omega)
   zPi
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx9:ℤ:=(if 0<zg then 1 else 0)
  let zmx11:ℤ:=(max (0) (zth-zdq0-za-1+0))
  let zdq12:ℤ:=((1+zmx11)/2)
  let zdq13:ℤ:=((za)/2)
  let zdq14:ℤ:=((zR-zT)/8)
  let zdq15:ℤ:=((zg-zyy)/4)
  let zdq16:ℤ:=((zX)/4)
  let zdq17:ℤ:=((zY)/4)
  let zdq18:ℤ:=((zZz)/4)
  let zdq19:ℤ:=((zg-zyy)/8)
  let zdq20:ℤ:=((zU)/4)
  let zdq21:ℤ:=((zdq16+zdq20)/2)
  let zdq22:ℤ:=((zR-zT)/4)
  let zdq23:ℤ:=((zdq22)/2)
  let zdq24:ℤ:=((zdq16)/2)
  let zdq25:ℤ:=((zdq15)/2)
  let zdq26:ℤ:=((zdq17)/2)
  exact uCjO (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq12) (x12:=zdq13) (x13:=zdq14) (x14:=zdq15) (x15:=zdq16) (x16:=zdq17) (x17:=zdq18) (x18:=zdq19) (x19:=zdq20) (x20:=zdq21) (x21:=zdq22) (x22:=zdq23) (x23:=zdq24) (x24:=zdq25) (x25:=zdq26) (x26:=zfee) (x27:=zg) (x28:=zg1) (x29:=zh) (x30:=zk) (x31:=zl) (x32:=zm) (x33:=zmx1) (x34:=zmx11) (x35:=zmx9) (x36:=zo) (x37:=zs) (x38:=zth) (x39:=zw) (x40:=zy) (x41:=zyy) (x42:=zzd)
   om5
   wqp
   wlh
   wrx
   zkA
   zjD
   ziP
   om2
   wpE
   wzY
   wn4
   wn4
   wpE
   zil
   qaa
   wzY
   zpE
   zyg
   zjn
   zyM
   zaA
   zyg
   zjn
   zyM
   zaA
   r5
   (wnt r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (woA r11)
   (ws1 r12)
   r13
   r17
   (om9 r18)
   (om1 r19)
   r28
   (wuc r30)
   r32
   (wyN r37)
   (zjg r40)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (wvG r48)
   (wwh r48)
   (wsB r48)
   (wsd r49)
   (zkS r49)
   (wnT r49)
   (wpK r54)
   (wjl r55)
   (wjI r55)
   (wjI r56)
   (zk6 r57)
   (zgB r59)
   (wjl r60)
   (wjI r60)
   (zht r61)
   (wsy r62)
   (zg0 r63)
   (wpc r64)
   (wpc r65)
   (wpc r67)
   (zt1 r68)
   (qny r69)
   (qc7 r70)
   (by clear*-r74;omega)
   (by clear*-r75;omega)
   (jtz r84)
   (by clear*-no;omega)
   qFn
   jwq
   qJr
   (by clear * -;omega)
   zz2
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   zBX
   zLK
   zPi
   wsv
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(min (zdq0) (zth-zm))
  let zmx3:ℤ:=(max (0) (zth-zdq0-za))
  let zdq4:ℤ:=((1+zmx3)/2)
  let zmx5:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx6:ℤ:=(max (za+3*1) (zmx5))
  let zmx7:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx8:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zmx9:ℤ:=(if 0<zg then 1 else 0)
  let zmx10:ℤ:=(if 0<zg1 then 1 else 0)
  let zmx11:ℤ:=(max (0) (zth-zdq0-za-1+1))
  let zdq12:ℤ:=((1+zmx11)/2)
  let zdq13:ℤ:=((za)/2)
  let zdq14:ℤ:=((zR-zT)/8)
  let zdq15:ℤ:=((zg-zyy)/4)
  let zdq16:ℤ:=((zX)/4)
  let zdq17:ℤ:=((zY)/4)
  let zdq18:ℤ:=((zZz)/4)
  let zdq19:ℤ:=((zg-zyy)/8)
  let zdq20:ℤ:=((zU)/4)
  let zdq21:ℤ:=((zdq16+zdq20)/2)
  let zdq22:ℤ:=((zR-zT)/4)
  let zdq23:ℤ:=((zdq22)/2)
  let zdq24:ℤ:=((zdq16)/2)
  let zdq25:ℤ:=((zdq15)/2)
  let zdq26:ℤ:=((zdq17)/2)
  exact uCjP (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq12) (x12:=zdq13) (x13:=zdq14) (x14:=zdq15) (x15:=zdq16) (x16:=zdq17) (x17:=zdq18) (x18:=zdq19) (x19:=zdq20) (x20:=zdq21) (x21:=zdq22) (x22:=zdq23) (x23:=zdq24) (x24:=zdq25) (x25:=zdq26) (x26:=zdq4) (x27:=zfee) (x28:=zg) (x29:=zg1) (x30:=zh) (x31:=zk) (x32:=zl) (x33:=zm) (x34:=zmx1) (x35:=zmx10) (x36:=zmx11) (x37:=zmx2) (x38:=zmx3) (x39:=zmx5) (x40:=zmx6) (x41:=zmx7) (x42:=zmx8) (x43:=zmx9) (x44:=zo) (x45:=zpi) (x46:=zs) (x47:=zth) (x48:=zw) (x49:=zy) (x50:=zyy) (x51:=zzd)
   wn2
   om5
   wqp
   wri
   wlh
   wvW
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zbn
   zfj
   wyF
   zlV
   zj4
   wyR
   woX
   wuf
   zdj
   wrx
   wqM
   qQn
   qiU
   qaK
   om2
   om0
   wpE
   wzY
   wn4
   wn4
   wn4
   wpE
   zil
   qaa
   wzY
   zpE
   zyg
   zjn
   zyM
   zaA
   zyg
   zjn
   zyM
   zaA
   r5
   (wtJ r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (wxN r11)
   (zke r12)
   r13
   (om3 r14)
   r17
   (om9 r18)
   (om1 r19)
   (wrn r20)
   (wum r21)
   (wjR r22)
   (wzG r23)
   (wjo r24)
   (woW r25)
   (zgC r25)
   r28
   (wuc r30)
   (wrj r30)
   r32
   (wsT r37)
   (wzt r38)
   (qfR r40)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (zca r47)
   (wvG r48)
   (wwh r48)
   (wsB r48)
   (wsd r49)
   (wnT r49)
   (wpK r54)
   (wjl r55)
   (wjI r55)
   (wjl r56)
   (wjI r56)
   (zk6 r57)
   (zgB r59)
   (wjl r60)
   (wjI r60)
   (qOg r61)
   (wsy r62)
   (zg0 r63)
   (wpc r64)
   (wpc r65)
   (wpc r67)
   (zt1 r68)
   (qny r69)
   (qc7 r70)
   (xCB r71)
   (by clear*-r74;omega)
   (by clear*-r75;omega)
   (by clear*-r80;omega)
   (by clear*-r84;omega)
   (by clear*-r90;omega)
   (by clear*-no;omega)
   qOV
   xB1
   wy4
   (by clear * -;omega)
   zLK
   (by clear * -;omega)
   zPi
   qJr
   wui
   (by clear * -;omega)
   jwq
   zA9
   zcE
   (by clear * -;omega)
   qHF
   (by clear * -;omega)
   (by clear * -;omega)
   wwu
   qwS
   zk7
   (by clear * -;omega)
   (by clear * -;omega)
   xJK
   qHF
   jau
   xxY
   qRE
   (by clear * -;omega)
   zdw
   (by clear * -;omega)
   jyM
   qOi
   qom
   (by clear * -;omega)
   zOC
   xfJ
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(max (0) (zth-zdq0-za))
  let zdq4:ℤ:=((1+zmx3)/2)
  let zmx5:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx6:ℤ:=(max (za+3*1) (zmx5))
  let zmx7:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx9:ℤ:=(if 0<zg then 1 else 0)
  let zmx10:ℤ:=(if 0<zg1 then 1 else 0)
  let zdq13:ℤ:=((za)/2)
  let zdq14:ℤ:=((zR-zT)/8)
  let zdq15:ℤ:=((zg-zyy)/4)
  let zdq16:ℤ:=((zX)/4)
  let zdq17:ℤ:=((zY)/4)
  let zdq18:ℤ:=((zZz)/4)
  let zdq19:ℤ:=((zg-zyy)/8)
  let zdq20:ℤ:=((zU)/4)
  let zdq21:ℤ:=((zdq16+zdq20)/2)
  let zdq22:ℤ:=((zR-zT)/4)
  let zdq23:ℤ:=((zdq22)/2)
  let zdq24:ℤ:=((zdq16)/2)
  let zdq25:ℤ:=((zdq15)/2)
  let zdq26:ℤ:=((zdq17)/2)
  exact uCjQ (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq13) (x12:=zdq14) (x13:=zdq15) (x14:=zdq16) (x15:=zdq17) (x16:=zdq18) (x17:=zdq19) (x18:=zdq20) (x19:=zdq21) (x20:=zdq22) (x21:=zdq23) (x22:=zdq24) (x23:=zdq25) (x24:=zdq26) (x25:=zdq4) (x26:=zfee) (x27:=zg) (x28:=zg1) (x29:=zh) (x30:=zk) (x31:=zl) (x32:=zm) (x33:=zmx1) (x34:=zmx10) (x35:=zmx3) (x36:=zmx5) (x37:=zmx6) (x38:=zmx7) (x39:=zmx9) (x40:=zo) (x41:=zpi) (x42:=zs) (x43:=zth) (x44:=zw) (x45:=zy) (x46:=zyy) (x47:=zzd)
   om5
   wqp
   wri
   wlh
   wog
   wnx
   wjO
   wjP
   zbn
   zfj
   wyF
   zlV
   wyR
   wst
   woX
   wqM
   wrx
   om2
   om0
   wpE
   wzY
   wn4
   wn4
   wn4
   wpE
   zil
   wn4
   wsU
   qYL
   qaa
   wzY
   zpE
   zjn
   zyM
   zaA
   zyg
   zjn
   zaA
   r5
   (wtJ r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (wxN r11)
   (zke r12)
   r13
   (om3 r14)
   r17
   (om9 r18)
   (om1 r19)
   (wrn r20)
   (wjR r22)
   (wzG r23)
   (wjo r24)
   (woW r25)
   r28
   (wrY r30)
   (zdl r30)
   r32
   (wsT r37)
   (wzt r38)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (zca r47)
   (wvG r48)
   (wwh r48)
   (wsB r48)
   (wsd r49)
   (zkS r49)
   (wnT r49)
   (wpK r54)
   (wjl r55)
   (wjI r55)
   (wjl r56)
   (wjI r56)
   (zk6 r57)
   (wjl r60)
   (wjI r60)
   (qJ2 r61)
   (wsy r62)
   (zg0 r63)
   (wpc r64)
   (wpc r65)
   (wpc r67)
   (zt1 r68)
   (qny r69)
   (qc7 r70)
   (xCB r71)
   (by clear*-r74;omega)
   (by clear*-r80;omega)
   (by clear*-r84;omega)
   (by clear*-r85;omega)
   (by clear*-r90;omega)
   (by clear*-no;omega)
   xF1
   xB1
   (by clear * -;omega)
   zd6
   qlc
   zcE
   zL8
   zz2
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   zIt
   jy0
   (by clear * -;omega)
   zLK
   qom
   wsk
   wsv
   xJK
   zKd
end ProximityPrize.SubmissionBinaryLower.uhf
end

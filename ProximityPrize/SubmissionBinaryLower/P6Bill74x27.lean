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
private abbrev JA:=(uM 0x4e08259)
private abbrev JB:=(uA 0xba4255)
private abbrev JC:=(uAF 0x489048123104805f)
private abbrev JD:=(uE 0xae4640415e)
private abbrev JE:=(uE0 0xfc6383f186980f1a3f47c744ae3c91cb6974889)
private abbrev JF:=(uCR 0x95e11c2f318101614bd5e45542c9e15594ba479)
private abbrev JG:=(jU 4233992 0x78810447d91c7)
private abbrev JH:=(uE0 0xfc6383f186980f1a3f47c354ae3c91cb6974889)
private abbrev JI:=(jU 6359700 0x3f60f1fb31383d897e8e62d2a3c034d46e950a3c3)
private abbrev JJ:=(d 80 JG (d 84 JA (d 4 JH JI)))
private abbrev JK:=(uUr 0x40f10204afb108ae53948f)
private abbrev JL:=(uN3 0x3f02c69968fe8f196000b70cf9077)
private abbrev JM:=(uUr 0x7d0b998244bb8ce573cabe8f)
private abbrev JN:=(uAF 0x4095c4129b009080)
private abbrev JO:=(uP0 0x49f0389063023f4777fd68f)
private abbrev JP:=(uIU 0x1c840e200980057b05013fca2bbe)
private abbrev JQ:=(uHW 0x8e4042404943436551)
private abbrev JR:=(uIF 0x86d03411c0799c272501)
private abbrev JS:=(uB 0x5550087)
private abbrev JT:=(uE3 0x7fff27e0f8e9c7abf47f73624c3124500d57e3d7a3902679c1)
private abbrev JU:=(uAu 0x3a72de3874e3d77d2ef80006c98f066c9a33febc8105f)
private abbrev JV:=(d 60 (uAo 0x1bd39f6adf86f9a4da5f7f7c6c6c5cfecd06c9918d915332d936bb6869711) (uDX 0x23e9a6cbf35228bfc47ed47ae352f7fc4e918387e7d72d0d49c8e1e0298f91e9eaecb059f))
private abbrev JW:=(uIG 0x8e404180404943436551)
private abbrev JX:=(d 7 JS (jU 3187468 0x86ca4f721212c0300161))
private abbrev JY:=(uCu 0x8f60e872169c18c41)
private abbrev JZ:=(jU 6394510 0x72fe1f94ddfcc72c171e005b059b83b)
private abbrev Ja:=(d 4 (uNs 0xfa3388c27161c52763145a570c8e2ca5e51) (uNs 0xfa3388c27161c52763145a57009e2ca5e41))
private abbrev Jb:=(jU 4266638 0xc7f86b778c80175591d1e12c84f)
private abbrev Jc:=(uKw 0xf5e3c7e66efec0f705c780534a73712427)
private abbrev Jd:=(jU 5317264 0x1a1f2c0fbe57cd0622dd5218c855fd141)
private abbrev Je:=(d 4 Jd (uMM 0xd0f9607df2be683116ea90000c855fd121))
private abbrev Jf:=(s 5 8 19 0x684b20e08060216167e12121836a6421336f21)
private abbrev Jg:=(uBX 0x168dd1afc621c9160cd9b165e1e3264d1224764fcf9b24e45c99f9)
private abbrev Jh:=(uON 0x2c8dc8d7e310e78b066cd8b17878c99f446e48c9a192599)
private abbrev Ji:=(uF7 0x35acfc498ae5a31eb5ef36ae5d1301c48b16c55bfe1)
private abbrev Jj:=(uJu 0x17d55ff0159118879b3d0b03015d87d17bb01011525131f03615bf1b6f5b212122025d1)
private abbrev Jk:=(uBV 0x24fbc58cdcc69f39d09c2a89865f11f8029)
private abbrev Jl:=(uFk 0x17df3f8727fcf2f0f47fc774353413cb113943f31b131342001247119)
private abbrev Jm:=(uCR 0x95e11c2f318101614bd3e55542c9e15594ba479)
private abbrev Jn:=(uAc 0x2688c232650441)
private abbrev Jo:=(uVB 0x3055f594c04a4aee695d6ba8f)
private abbrev Jp:=(uF8 0x1d2efdbf2d187166fd3c1023b4e2d0e141027f1)
private abbrev Jq:=(uBo 0xceecf0f0d259b063974de6d0ac3f6684b656ce84021)
private abbrev Jr:=(uLS 0x32d37a7b8fb917c98d18f28c1818b9798e39b18080928ea48791ec79b16df393b971a0a0a1019d184ea1ad)
private abbrev Js:=(uEk 0x41e110387409010040210402488a3c442b)
private abbrev Jt:=(uA 0xb44062)
private abbrev Ju:=(uAc 0x2468c232750441)
private abbrev Jv:=(uA 0x837d57)
private abbrev Jw:=(uA 0xbf4258)
private abbrev Jx:=(uYN 0x1c4a73b3c62204a1fd5e4)
private abbrev Jy:=(uO 0x834)
private abbrev Jz:=(uCt 0x10e228b8942013a748421)
private abbrev J0:=(uHS 0x1320c189111554285635)
private abbrev J1:=(uBg 0xf9e1e2037a70f49e41f0545d2c55dfa69)
private abbrev J2:=(jU 4236039 0x3d210c23273af)
private abbrev J3:=(uIa 0x1fb0785aa426f93a1f87a931c3f118871939f0f59)
private abbrev J4:=(uCu 0x2234008a11d1d40841)
private abbrev J5:=(uB 0x5550485)
private abbrev J6:=(uAz 0x80cf4825d)
private abbrev J7:=(uA0 0x108524010481231048461)
private abbrev J8:=(uA 0xb84956)
private abbrev J9:=(uKw 0x7e3c799c3f5998f3f8009e94e7791242b)
private abbrev JAA:=(uU 0x96c010481231048063)
private abbrev JAB:=(uO 0x836)
private abbrev JAC:=(jU 5278347 0xf93243c28171cf93bda3)
private abbrev JAD:=(uBe 0x2442049d)
private abbrev JAE:=(jU 4233995 0x3f3ec060909f0ef1a7f1)
private abbrev JAF:=(jU 4233995 0x3f3ec06090970ff1a7f1)
private abbrev JAG:=(uIg 0x1fe7f783361c9a5c101fb4e2d5e0c102bf1)
private abbrev JAH:=(uN3 0x7f9fd1e33c07acbfb0670b1d5e23f1)
private abbrev JAI:=(uI 0x808d7d57)
private abbrev JAJ:=(jU 4233991 0x1f2231067b1df)
private abbrev JAK:=(uAF 0x4390a59209194041)
private abbrev JAL:=(uIg 0x1fe7eb9b361c5a7c101fb4e2d5e0c102bf1)
private abbrev JAM:=(d 15 (uA8 0x7f9fae6cd8712052e0829160440f1e40421c1837f1) (d 12 JAL (jU 6331030 0x3fcfd0f61d8703cc29711621c4423c8b41a1c6215c79)))
private abbrev JAN:=(uPp 0xdf00018c5f8fca33dc8f)
private abbrev JAO:=(jU 4227599 0x7b3ce18030222c738120e3c1)
private abbrev JAP:=(uBb 0x10b0724088402310094be3d)
private abbrev JAQ:=(uL 0x36d5)
private abbrev JAR:=(jU 7414417 0x865c94dc7df2eb0e1708e290081040414ff81)
private abbrev JAS:=(uAF 0x42246cc2912c8050)
private abbrev JAT:=(uUq 0x3f3ec040055e2bd234fd3f1)
private abbrev JAU:=(uDz 0x4fb6feb9382f0b82e13f79b945d28e2424e93c10accbd87cdc9d)
private abbrev JAV:=(uF8 0x7f9fde0c9830eaf0407e5e7169fe20c102bf1)
private abbrev JAW:=(uCW 0x9f6dfd72705e1705c27ef3728ba51c4849d1b8395997b0f94ac9d)
private abbrev JAX:=(d 17 (uUq 0xdf0001007f8fca32ebcc8f) (jU 3181200 0xe287c001401d8f0b079f158723))
private abbrev JAY:=(jU 6331029 0x9dfdb2609880d634445811c474d46884e9f129f41a67f)
private abbrev JAZ:=(jU 4233998 0x1e48f8000c119cc10ff1a7f1)
private abbrev JAa:=(s 4 9 12 0x22a00843d82940a4400aa050240)
private abbrev JAb:=(uCs 0x812027804123202c214725334e31)
private abbrev JAc:=(jU 7377436 0x9f8f43d3935c5c0f3c3c27bc03d700b6a3ea03d07885193c04dc23eaac85)
private abbrev JAd:=(uPs 0x6f38210cd0671431fe711f)
private abbrev JAe:=(uF3 0x1f9d1fb1e70cf01f9f4fcd5d0792391ddf674889)
private abbrev JAf:=(uA 0xb44061)
private abbrev JAg:=(jU 4233991 0x1e604107fa1cf)
private abbrev JAh:=(uM 0x4f4825c)
private abbrev JAi:=(uAc 0x2548b232710441)
private abbrev JAj:=(jU 4231947 0x29f3e04c24530ee69b9)
private abbrev JAk:=(uYW 0x5cf9f04c24a6133a788f9f99e9)
private abbrev JAl:=(jU 4233991 0x1e604107f99d7)
private abbrev JAm:=(d 95 (d 4 JAi (uYW 0x5cf9f04c249e173a788f9f99e9)) (jU 4231947 0x29f3e04c244f0fe69b9))
private abbrev JAn:=(jU 6357517 0x3f0161931607fc3cc107da2c28f)
private abbrev JAo:=(uU 0x91914c04020110844c)
private abbrev JAp:=(jU 6390290 0xe87e2c7c0c6df0f8320101f1974e86b05020ae1)
private abbrev JAq:=(d 15 JAn (uC4 0x3f8a1d390987befcc936203ec07500862fb028c9abf1))
private abbrev JAr:=(jU 6359566 0x7e16c9c5c7fd1e70301317170b1f)
private abbrev JAs:=(uO2 0x53f133c9920e792f083853db14efd212f825c25e2ca029048792f7726d92669b65b241eb58405d24933)
private abbrev JAt:=(uA 0x847e56)
private abbrev JAu:=(uCy 0x64df5f8b31f8c66d3e03d3cf105f59484992909f385c6e1)
private abbrev JAv:=(uGv 0x7320fcbf47c73e1c3b33f207c9f648af2e284a41267e79524802791)
private abbrev JAw:=(uAe 0x3ebf8798fc637e3d1e9e42fa12a6d38f3f38023dc0922b)
private abbrev JAx:=(uJb 0x3f9b99c4f03cd8b3f0fe3f9c652552b2539de8655)
private abbrev JAy:=(uHl 0x3a7f3b09626c7253c202e4b0483cf4083702e0df9)
private abbrev JAz:=(jU 6394512 0x1d3f9fcc4d8e5a78407d89f2d2c0b840af9)
private abbrev JA0:=(jU 6328982 0x1f3f9d921c98707b4f20bc872447a2e19b85c8563d)
private abbrev JA1:=(uHi 0x7cde8f192e30c33c70cf47ce610b9638e98e6bcf14215f1)
private abbrev JA2:=(uCy 0x1f5f8b31f8c66d3e03dc7882f9c6524a4c9484f9c2e3725)
private abbrev JA3:=(uGv 0x83f2fd1f1cf870eccfc81f3cc915e3c38a12720933f3ca924013c99)
private abbrev JA4:=(uFY 0x271c603c69a5c78c82171c868433e0287f)
private abbrev JA5:=(uDM 0x6279dc6078d34f96829715e1f33b96205228aeb9)
private abbrev JA6:=(uJc 0x8e607989e978130917c8f9389a73312201352579)
private abbrev JA7:=(jU 6328982 0x1f3f9d921c98707b43a20bc87847a3e119c05c6e3d)
private abbrev JA8:=(jU 6328983 0x1f3f9d921c98707b43a20bc87847a2e199c05c8563d)
private abbrev JA9:=(uFY 0x271c603c69a5c78881005d068433c0287f)
private abbrev JBA:=(uXG 0xefe14faaf09b0af4af0ef6773f3b12b0f30833af00a00a3571834411a744114116157833af20a20a67)
private abbrev JBB:=(uFk 0x7fc31579cb830703434ff4742201a0a535f32f51fd2005a2a572b9)
private abbrev JBC:=(uE0 0x11c603c69a5c78881005d164733c02848857)
private abbrev JBD:=(uAF 0x4cd0482629048062)
private abbrev JBE:=(uCM 0x5044859245ca9632)
private abbrev JBF:=(s 6 8 11 0x88408180a7418043846381)
private abbrev JBG:=(uE 0x8a6b424865)
private abbrev JBH:=(uDL 0x1a7a2f97d1633430c177c4f9a0410808a09f56dbc4)
private abbrev JBI:=(jU 5347983 0x3f1fc1a325c70e9cb92e99b28fce2fd9af)
private abbrev JBJ:=(uB 0x56d0087)
private abbrev JBK:=(uGJ 0xf4f7f8f0b4b38bef178178b3b0000232b1b571b53435b3b20203f34)
private abbrev JBL:=(d 18 (uIo 0x74f7f1c29d0a6fe0915282e29d00016891d63d4a15a7481067) (uF6 0x1d2df87e9ef0d31c751c698bb0cf25c2b00c7d9e6ecaca8134b))
private abbrev JBM:=(uA8 0x7d5f2d19e70bc9705daf05daf48811da71e9c78b2ba00af)
private abbrev JBN:=(uDt 0x1fa6e30c34c07e16fe3cf3fc7244a91a9355f3d5053ca9)
private abbrev JBO:=(uGE 0x73d71605e2d2d2e5e2c2cac08096d05a4ef676460020025f)
private abbrev JBP:=(uA9 0x1bf32f33edf0bc3f3cbaf09e7f974e7c3931e6e78ff0c18bfaf2fefc7fa64cacdd)
private abbrev JBQ:=(d 4 (uGQ 0xbe8eff9f84ce6134b89e267301008865311dea466a345acce642210fc6411) (uIw 0x791dfe7c2cec2d2e2f167600004656247ae36a686b67640403f34))
private abbrev JBR:=(jU 6357641 0x3e2c57e15e001504cc0f)
private abbrev JBS:=(uGk 0x7a303c4cc7eae189d317c1793486729b5)
private abbrev JBT:=(uQZ 0x73d71605e2d2d2e5e208848096d05a4ef004a60020025f)
private abbrev JBU:=(uDU 0x9faff17097161e160676c9e53da7cb5b020217f2e2e71e8bd1fd34f27d911119f83f3f)
private abbrev JBV:=(jU 9542174 0x5f63fdf37dfe5e1870c582aedb71e7c83f2539e6c029014b2bd19ef889f38f1680fde6c829414e7)
private abbrev JBW:=(uG8 0x187f7bcf94f263e6261efd3d4f263e600008ea64ce6d64e3dde398f9a0201f3a19)
private abbrev JBX:=(jU 9574933 0xff9f1f9343391efa39f80d05299108b0885e4d03fc0b44159a57)
private abbrev JBY:=(uAz 0x83411cc5b)
private abbrev JBZ:=(jU 4233991 0x83c0843a1bf)
private abbrev JBa:=(uA 0xb24057)
private abbrev JBb:=(uM 0x435cc5b)
private abbrev JBc:=(d 80 JBb (uYa 0x1eee807008c28727b414a2608d6573ebe4))
private abbrev JBd:=(uE 0xa74641415e)
private abbrev JBe:=(uY2 0x59e62989675d52168380f1af5f881)
private abbrev JBf:=(uRJ 0xc1482400811084210d85102d0b558260e009058712c41b46dc)
private abbrev JBg:=(uM5 0x3028581c068340a3216841480b01e84183d202210a10483101)
private abbrev JBh:=(jU 6363662 0xc1f8cb2cc7dd14d865bf5f481)
private abbrev JBi:=(uN3 0xf62c3f196598fb8002bc1cbf8877)
private abbrev JBj:=(uMJ 0x3e3c3cbcd6b0f3cbe002fe5f908579)
private abbrev JBk:=(uVO 0x160fc3162c63d0107da2820e)
private abbrev JBl:=(uJV 0x846a908c4a3f9d6561c92aedca1e449)
private abbrev JBm:=(uIe 0xc23ad108e32cff3082cb1d07927836f31104fc899)
private abbrev JBn:=(uQU 0x1833a6b0e1933f4616936e22b89a7c421de90a9)
private abbrev JBo:=(d 12 (uAd 0x311ec9e239acfe3c42d67263d175b74f213087f44d) (jU 6357400 0xc23ad108e32df3082cb1d0791f010dbcc44047c899))
private abbrev JBp:=(uZS 0x2c7e6b5878fb5800ae1be43b)
private abbrev JBq:=(uCc 0x8ca152158e19a1)
private abbrev JBr:=(d 19 JBk (uN3 0x471a1f8cb28021f010051ae2077))
private abbrev JBs:=(uNg 0xe9ddbca87d55400ceb72233)
private abbrev JBt:=(jU 4233992 0x797d88843a1bf)
private abbrev JBu:=(uB 0x5410485)
private abbrev JBv:=(uSG 0x127b3b81c040628210413c114215c217c41)
private abbrev JBw:=(uP 0x5c4a810b8)
private abbrev JBx:=(uM 0x421c255)
private abbrev JBy:=(jU 5311118 0x1f3e3a15311e8b47e042d5683c)
private abbrev JBz:=(uIE 0x8110044211190c7314)
private abbrev JB0:=(jU 6363661 0x1fa1632c731ec21b5f0df9106f)
private abbrev JB1:=(uA 0x826653)
private abbrev JB2:=(uPz 0x1f50882231e50401c0c241bf2ce2)
private abbrev JB3:=(uEg 0x8741404a40707b4846421318)
private abbrev JB4:=(uB6 0x1c0bb160e9eb86cc491a)
private abbrev JB5:=(uAU 0xc020a761606a766661a2a960)
private abbrev JB6:=(jU 7475614 0x1e546fba37c5309d2709de9fb277a8a0a4c4f062906f08d12047afb4f3277d7bf45bc)
private abbrev JB7:=(uCU 0x7e0469acc043c78400b886fd04c37)
private abbrev JB8:=(uAk 0x8b424242407211202a4c7014222a)
private abbrev JB9:=(uBb 0x8f018121856442488e2620)
private theorem bk {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) -> False) (r:known c (follow g i true) -> False) (h:known c g):False :=
 (choose h i).elim l r
private def uABX : RArray Formula := (b 52 (b 26 (b 13 (b 6 (b 3 jVmX (b 4 (l (q (a (a jVp jVAC) jVR))) (b 5 (l (o jVc2 (q (a (a jVf jVAR) jVU)))) jVCT))) (b 9 (b 7 (l (q (a (a (a jVV jVAR) jVI) jVB))) (b 8 (l (o jVCv (q (a (a (a jVs jVAC) jVN) jVD)))) (l (q (a jVFr jVAq))))) (b 11 (b 10 (l (q (a jVX jVEL))) (l (q jVzC))) (b 12 (l (o (q (a jVm jVGI)) (q jVzD))) (l (q jVfS)))))) (b 19 (b 16 (b 14 jVTN (b 15 (l jVmY) (l (q (a (a jVd jVAB) (v 4)))))) (b 17 (l (q jVmZ)) (b 18 (l (o (q (a (a jVw jVAS) jVY)) jVma)) (l (q (a (a jVa jV5) (m 4 jVAB))))))) (b 22 (b 20 (l (q jVmb)) (b 21 (l (o (q (a jVdR jVML)) jVmc)) jVBv)) (b 24 (b 23 (l (q (a (a (a jVv jVAR) jVI) jVW))) (l (o jVCX (q (a (a (a jV9 jVAC) jVN) jVx))))) (b 25 jVXM (l jVmd)))))) (b 39 (b 32 (b 29 (b 27 (l jVme) (b 28 (l jVmf) (l (q jVdH)))) (b 30 jVaz (b 31 jVa0 jVIt))) (b 35 (b 33 jVCU (b 34 (l (q (a (a jVfT jVCe) jVAW))) (l (q (a (a (a jVD jVx) jVCL) jVAO))))) (b 37 (b 36 (l (q (a (a jVAC jV1) jVAs))) (l (q (a jVPP jVAt)))) (b 38 jVBy (l jVl6))))) (b 45 (b 42 (b 40 jVXQ (b 41 jVD7 jVXD)) (b 43 jVA9 (b 44 jVBh jVEK))) (b 48 (b 46 (l (q (a (a jVt jVAD) jVj))) (b 47 (l (q (a (a jV1 jVAH) (v 0)))) (l (q jVmg)))) (b 50 (b 49 (l jVmh) (l (o (q (a (a jVAC jVR) jVN)) (q (a (a (a jVAC jVR) jVD) jVAl))))) (b 51 (l jVmi) (l (q (a (a (a (a (a jV1 jVi) jVB) (v 4)) jVZ) (v 3)))))))))) (b 78 (b 65 (b 58 (b 55 (b 53 (l (q (a jV3 jVz))) (b 54 (l (q (a jV5 jVu))) (l (q (a jVKp jVCg))))) (b 56 (l (o jVDd (q (a jV4 jVd)))) (b 57 (l (o jVDd (q (a jVGn jVa)))) jVBe))) (b 61 (b 59 jVB1 (b 60 (l jVmj) (l (o jVDW (q (a (a jVR jVB) jVAr)))))) (b 63 (b 62 jVFA (l (q jVzE))) (b 64 (l (q jVzF)) (l (q (a (a (a (a (a (v 6) jV1) jVAs) jVE) jVB) jVAu))))))) (b 71 (b 68 (b 66 (l (q (a (a (a (a (a (v 9) jV1) jVi) jVAU) jVB) (v 4)))) (b 67 (l (q (a (a (a (a (a jVC jVt) jVh) jVAK) jVD) jVY))) jVME)) (b 69 jVK8 (b 70 jVK9 jVLA))) (b 74 (b 72 (l (q jVmk)) (b 73 (l jVml) (l jVmm))) (b 76 (b 75 (l (o (q (a (a jVJc jVAs) jVFM)) (q (a (a jVJc jVA7) jVGB)))) (l (o (q (a (a (a jVAt jVCc) jVe) jVG)) (q (a (a (a jVh jVAB) jVl) jVAU))))) (b 77 (l (o (q (a (a (a jVBO jVDw) jVe) jVG)) (q (a (a (a jVS jVAK) jVi) jVAS)))) (l (q jVdI))))))) (b 91 (b 84 (b 81 (b 79 (l (q (a (a (a (a (a (a jVc9 jV0) jVJ) jVAo) jVe) jVAv) jVH))) (b 80 jVHz (l (o (q (a (a (a (a (a (a jVD jVt) jVC) jVh) jVAK) jVY) jVM)) (q (a (a (a (a (a (a jVDV jV1) (v 9)) jVi) jVAU) (v 4)) jVo)))))) (b 82 jVCb (b 83 (l (o (q (a (a (a (a (a (a jV2 jVBD) jVI) jVm) jVB) jVx) jVg)) (q (a (a (a (a (a jVA2 jVN) jVX) jVD) jVW) jVT)))) (l jVfQ)))) (b 87 (b 85 jVmn (b 86 (l (o (q (a (a (a (a (a (a jVN jVs) jVAC) jVD) jVq) jVM) jVr)) (q (a (a (a (a (a (a jVEE jVV) jVAR) jVB) jVK) jVo) jVc)))) (l (o (q (a (a (a (a (a (a (a (a (a jVFq jVGB) jVF) jVY) jVAi) jVAX) jVl) jVr) jVJ) (v 1))) (q (a (a (a (a (a (a (a (a (a jVT jVDw) (v 7)) (v 4)) jVAg) jVAe) jVS) jVc) jVG) jVe)))))) (b 89 (b 88 (l (o (q (a (a jVFq jVx) jVt)) (q (a (a jVT jVW) jV1)))) (l (o (q (a (a (a (a (a jVFU jVE) jVl) jVg) jVo) jVAB)) (q (a (a (a (a (a jVI (v 5)) jVS) jVT) jVM) jVAS))))) (b 90 (l (o (q (a (a (a (a (a (a (a (a jVHM jVAo) jVCL) jVAO) jVJ) (v 5)) jVe) jVM) jV0)) (q (a (a (a (a (a (a (a (a jVW jVAz) jVCe) jVAW) jVG) jVE) (v 1)) jVo) jV4)))) (l (o (q (a (a (a (a (a jVEE jVg) jV1) jVi) jVP) jVE)) (q (a (a (a (a (a jVN jVT) jVt) jVh) (v 3)) (v 5))))))))) (b 97 (b 94 (b 92 (l (o (q (a (a (a (a (a (a (a jV2 jVGM) jVN) jVEA) jVb) (v 7)) jVB) jVAu)) (q (a (a (a (a (a (a jVIo jVI) jVCg) jVO) jVF) jVD) jVAl)))) (b 93 (l (o (q (a (a (a (a (a jVFq jVJ) jVl) jVAv) jVb) jVAi)) (q (a (a (a (a (a jVT jVG) jVS) jVA8) jVO) jVAg)))) (l (o (q (a (a (a (a (a (a (a (a (a (v 5) (v 7)) jVB) jVAu) jVDf) jVBO) jVr) jVG) jVT) jVAK)) (q (a (a (a (a (a (a (a (a (a jVFc jVF) jVD) jVAl) jVDj) jVA7) jVc) jVJ) jVg) jVAU)))))) (b 95 (l jVbl) (b 96 (l (o (q (a (a (a (a jVNI jVi) jVU) jVJ) (v 4))) (q (a (a (a (a jVAC jVh) jVR) jVG) jVY)))) (l (o (q (a (a (a (a (a (a (a (a jVGA jVAP) jV9) jVAC) jVB) jVCe) jVAs) jVFM) jVJ)) (q (a (a (a (a (a (a (a (a jVR jVAL) jVv) jVAR) jVD) jVCL) jVAt) jVCc) jVG))))))) (b 100 (b 98 (l (o (q (a (a (a (a (a (a (a (a (a (a (a jVGA jVAP) jVS) jVc) jVg) jVG) jVP) jVY) jVO) jVF) jVq) jVAX)) (q (a (a (a (a (a (a (a (a (a (a (a jVR jVAL) jVl) jVr) jVT) jVJ) (v 3)) (v 4)) jVb) (v 7)) jVK) jVAe)))) (b 99 (l (o (q (a (a (a (a (a (a (a (a (a jVY8 jVI) jVb) (v 0)) jVS) (v 7)) jVq) jVr) jVFM) jVR)) (q (a (a (a (a (a (a (a (a (a jVAR jVN) jVO) jVj) jVl) jVF) jVK) jVc) jVCc) jVU)))) (l (o (q (a (a (a (a (a (a (a (a jVY8 jVB) jVA4) jVBk) jVAv) jVAk) jVAi) jVR) jVAe)) (q (a (a (a (a (a (a (a (a jVAR jVD) jVBI) jVBq) jVA8) jVAh) jVAg) jVU) jVAX)))))) (b 102 (b 101 (l (o (q (a (a (a (a jVI jVY) (v 5)) jVK) jVM)) (q (a (a (a (a jVFU (v 4)) jVE) jVq) jVo)))) (l (o (q (a jVYi jVr)) (q (a jVYh jVc))))) (b 103 (l (o (q (a (a (a (a (v 4) jVi) jVEi) (v 1)) jVAS)) (q (a (a (a (a jVOV jVh) jVD8) jVe) jVAB)))) jVmo)))))))
private theorem uCqg {c:Context} (h:known c (follow uABX.get 55 false)) : False :=
 Gap74.udp (d 79 (uA 0xaf405e) (d 80 (jU 4233992 0x78810447d99bf) (d 76 (d 84 JA (d 83 JB (d 81 JC (d 4 (d 86 (uYL 0x12f43a00411771e1443f554ddcd5) (d 87 JD (d 74 (d 23 JE JF) (uSD 0x137a2e83ca045ef0d1609cac6465fa9)))) (d 23 (uE1 0x3f18e0fc61a603c68fd1f1d12b8f000dcb6974879) (uCj 0xfc6383f186980f1a3f47c744ae3c8998ada5f14089)))))) (d 87 JD (d 84 JA (d 81 (uU 0x80a81048123104845d) (d 83 JB (d 4 (d 23 JE (d 74 JF (uCS 0x2578470bcc288101614bd5e45542c9e15594ba479))) (d 23 (jU 7473812 0x7f38371fce38973c712fe8b83712657c81e635d29187a403) (uSR 0x27c460f8052038a3eaf415c711184d4b9247029)))))))))) h (by decide +kernel)
private theorem uCqh {c:Context} (h:known c (follow (follow uABX.get 55 true) 79 false)) : False :=
 Gap74.udp (uA 0xaf405e) h (by decide +kernel)
private theorem uCqi {c:Context} (h:known c (follow (follow (follow uABX.get 55 true) 79 true) 83 false)) : False :=
 Gap74.udp JB h (by decide +kernel)
private def bKA:=tree85 d (fun i=>[JC,JJ,JA,JK,JL,JM,JN,JO,JP,JQ,JR,JS,JT,JU,JV,JW,JX,JY,JD,JZ,Ja,Jb,JH,JI,Jc,Je].getD i JC) (fun i=>[((fun t=>jU (t%268435456) (t >>> 28))),(uFc),(uDS),(uQM),(uU9),(uBz),(uHr),(uH7),(uEZ),(uKw),(uHi),(uP8),(uY4),(uDq),(uMg),(uGE),(uV5),(uXK),(uMk),(uH5),(uE1),(uCG),(uBX),(uES),(uGH),(uBq),(uOX),(uET),(uQ3),(uEU),(uS5),(uKH),(uBx),(uHU),(uaF),(uEO),(uCr),(uFB),(uK),(uQv),(uFo),(uG1),(uAo),(uA4),(uJa),(uEj),(uDn),(uDT),(s 5 11 20),(uHy),(uSy),(uRI),(uAC),(uWX),(uPN),(uG2),(uAP),(uVG),(uCi),(uBV),(uCP),(uR9),(uDC),(uQ2),(s 4 6 21),(uJT),(s 4 10 19),(uOF),(uAu),(uD1),(uVY),(uDX),(uGp),(uMY),(uD5),(uYj),(uDL),(uOc),(uW),(uSQ),(uGm),(uGT),(uCH),(uU2),(uOC),(uMb),(uJU),(uNm),(uQX),(uJz),(uOj),(s 5 7 13),(uTG),(uaA),(s 3 10 32),(uSh),(uDF),(uS9),(uLl),(uCc),(uBB),(uH6),(uC6),(uRW),(uMc),(uBA),(uAZ),(uHW),(uWW),(uEY),(uAG),(uDa),(uRP),(uIo),(uK0),(uCo),(uGD),(uOf),(uLJ),(uAx),(uT3),(uCY),(uB4),(uVt),(uWU),(uC5),(uA5),(uBs),(uCC),(uD3),(uXw),(uLm),(uDY),(uLX),(uC8),(uFz),(uCX),(uBo),(uDt),(uF4),(uJk),(uFX),(uCA),(uEb),(uHg),(uJo),(uD2),(uLK),(uMM),(uQz),(uIp),(uEk),(uDp),(uVd),(uZe)].getD i ((fun t=>jU (t%268435456) (t >>> 28)))) ((fun t=>jU (t%268435456) (t >>> 28))) 7 5 8
private theorem uCqj {c:Context} (h:known c (follow (follow (follow (follow uABX.get 55 true) 79 true) 83 true) 23 false)) : False :=
 Gap74.udp (d 67 (d 81 JC (d 56 JJ (d 86 (bKA 0x15140501038cfab0df2e066e05f77d987958580ab98a1893820c15033b6303117f722321f07731af0c78779e04f817869dec872a1c0af328448c949204c4f50225ff91490f01b840e0b0edf1e5e8e4f1c3ef7be0f8b0708ab8f0a6016c0f2f7125c8dd2282848cf87801d8de8f179c13c0fb7b40f4590825744c004e2e78a10c92642f0de66f8f2f11847e0f5ef3d07c58782125f494d35c23c96d090b89d48a1b8671c1666f8f2f709f83ef7bd07c5981095f414d3d40797b4245c436a4d051119e0ec038c6f478bce09e07dbda07a2c8412ba264dc5cf1421925485c17e3b844b1b9c03c0f0a6ec0ca0402095d1129e2724289e9264300ae44382c7e6313d626fcb8f35800a694cf42484e1004f627d3e17f0831f079fc1ed7f4f03f94b84faf80000672793c4e23439b98e074f90440015f11c23c40bd0bf11f821c5e0b9de0b9ae0b8cde8b03bc9ae0ef578040119a7e2a16229cac080297904430068e288a60fca1e2c9cb88faa15e09c0f8663e3b57a603e1023a2200180a250308b2c000950417c3d06e6f1f07c6995e0f7a9e8f200791f33fbd5fb0c4fa10be1602fbf05e05e0ba61cefe0f82f485023e5ca377f4a8927b10b007d53c07587a9d6273048079226284ce2b268f2559e4e4a5929d28b85a09e39b0b08eef85e2d2c2ccc0c6f831305e2c1ba2283305f158d57cf80548283b54e44203f296057a84eef6583a99e23f01043ac40c268442000e2fc178177c05d34bfa5e9123e5c4dc76efe95124f6215817bf05e05e0ba61cefe0f82f4891f2e22e3b77f4a8927b10b407ce479e7e2f8ee138b679386e79384eaf84f27a9e39a8728f5c78bc4997a55904a5d24932b6159e2e838c9118ae01c88d122f) (d 75 (d 82 JN (d 49 (bKA 0x545014045f8e2c1fe7a70178e8ff8ec0af32c1f100320af6e45ff907c86235efc7160ff3d380bc747fc760579960f80029057b722ffc84e4311ae10382dfe5c9c3fc787a3978f8b937fc6703434357f0c2e327377432e343379351421e8cf1fe0bde1fe0fc0fdc87c1f82f4dff1f0d34c14e3f03b17ccbf2c736d1050ec63ff2c987f1c3a32e3c5937f8cc0a142afc00e3666ed09714e2bc8662dc7058fe5930fe387465c78b26ff198142855f9c2624cdda12e284d8a2143617efe5930fe587465c78b26ff198142855f983626ed0971426c510a1a0b77f2c987f1c3a32e3c5937f8cc0a142afc90b666ed09714e28850cc57910e0b08bf1869968fe8f196000625c6004c8289e084829eaa5039e2d220e4fe7e6e23f06f3e4fe7e84f04f68f6644f4573fe18183fe0ebfe7de8e7e5fe98983fe5e644a13e117477ba267714e3e0e5c6ca1e30330706760eeec8c47a5c9c3ea13113bd33bca270a2210974b749fe09f5ff1f1fe7e6cf1f389cc7f93911709fc09f045d3783c8723becea76615e89feef278d8eab22808f4b03460026f09a0e660380000adeda0970e150a9b185084823017920981d1a21043954aabe24087e12f10f6af04f173f85dd5e4625f05f0577704020ee572bb5d0e49f477b9209072fab1082819c13403f01f97e79f0e7cefcb3170cb840864eb9716ccd88bae2c1a72850c7f838c0ce07e01cbf05e2cdc2c8d2fe978b2b020237271f07674bd911113cc4300fe8489d122b) (d 4 (bKA 0x5450111788c1f9a4058a3f7f08d2ae1c89d6ad9e4248304d0a05801c7f2c987f0c3a32e3c5937f8ccb93557e495b53765dd9aa254311ee44382c3818385f82716962e0697f4bc5838d810119b3ec0d2c889c409e1a0ef7894ba13f1fce3f019e368fd09e09f01d813e4041088ee64a45190c35227c4043f828660410111873a5ea7e13c139fc09de58f9fa6c13c684e4107b1c85d0f8176c2f9f2e27a286f8e59081921c120038bf05e2d2c8c1cefe78178b2b02026727674bd9111338389886237c89d1213) (d 20 (bKA 0x15140382dfe5c9c3fc787a3978f8b937fc6703434357f0e3e737b03232e343379351221e8cfff2e4e1fe5c3d1cbc7c5c9bfe3381a1a1abf841f19bba1971a19b8968c10ecafbfcb9387f8f0f472f1f1726ff8ce068686afe207ce6ee865c69c86f44087455c8872a85870637e09c0ba622e7874bfa5e912368d4e2e18a545c413c2f29f60d6da52ead2752ae6fe1d859fd481397091f80c8a12189a200cafd04c104311bef1304791b17c5cafe0be88e2e4b0badfd12c11c443ea232811c94906122aac48f2e420120884be250474791b17c5cafe0bea2052585d6fe89608e221f5119408e4a483091556247972100904425f12423871791a847c83c7a7384e8f07a5c0ff09be4c48f360724209c6b9143082ec9144c1344c9328c0d7b108a051fcf93e0773abea0381cd031850729fd240208402c4142686c3000e943ae05303269eced6361b3306ce876b41259ed4c46233190cad3fdbf9043627f898cc70af320d75a9342d48f7fa892881520407f9949e83e4c82bbe49db747fa43515f00c69894c48806137881ad29d258bee6e1f6221128844fe6e587338a144d662dc28b23d94fe28e53053454114978c0290a55d63edd0616b045b22c116376a0d0e483b22dee3f01a348ee7e61bfa55c8b8ed836be889c49ca73d3b36399f00149c200d8e7ea591612cc418c4d66da44dd433d94843923f797d858d7372e024ef1b5be2c442ca4c4ecbefcb3712422221a442f701414ed3b44043144445e229171272330d8ec660c0d106a4fb01826407887e14a50fc35b7289a20881bcdd38431a26a4b72dc0d3140dcded32c2ba2ff648380d0c08a01eb509091105117c0e20eb54a1372b7e0b7816e9f116e77010f2dfd29e96268db30c2b43cc35fdc9a00d1b000c047c5f211c7f9d1237) (bKA 0x1541d51417e1a7f9e1c9b817860c7bfe712f23c4df8622ccd0b3932056d8e21a9c722161cf9e04384f81b1d38f59fa3ef8204751c9b2204f931ebc9151023e88920e41bfc9040427c0c8e9c48549fa3e48f0408d29f9312bc91231f48510686fc72c1ae25b4a5d4c0a7e59d8dfc5a8d386ff853f47de2d49bc2d577fd1838a71237c441f63401f62449e47b0888a7e5a91109121119103e83ea8508cc6ddca5bcbecafbaa4a933ca93116e91829e3e3f83e0117a91a70860bf90d3a53e93f24b5fe4fdc77034bd11287f97fc9b4ab47c526ef1d82fd221d8d28e5133df669b28309b71a0849bae58d2bda79625a88e6bd3f7488889899d5050c841434f334fdb79efe24b14ce9853036dbfa3e487ba64a4148860522f88a36867c8ea4548533526a43086152022999f5229e7a7b3719ab8414ca281b8cfd4d9db40dcc37f9a58fffc8f49e84e3845c8b8bf82199717f9dfc17f17d2f95f4eff4b3bbe098131974f16af7c979fdf256010c209a724c158ab20a39a17138039d1351417e72c3fc2393e05e726ff8f825f8f24c10f8c05e041c6fa2ffa0fa1b0c71c16108bf02c0781cc28fe8f4100c44f191e451059e10609a160bc03915e63615b65664a29c67871962a7391b83131d3130336372804e5a64a61c68cc229aeaa6ca64849850b08801cbf3d55bc07eb3e5c1c85e1c47f73e50fdd3c7c7cbcc523c7d9c7f5d9fc8443d31f401c0c0130a129c0380504a0543b826cca1540188340324811875221b9875ce3964b3c6586183de3ae53678e0f4748472be3ae8f0411a990cc0391c9fd7fce1e59e7c3cfc7d73cd9abbf0690d2cc0fcb93a1397572f3ebe4d29a6f8845fccbed5e9ee4f3977cf6f000e5eeaf2ef72797d084ef42b2ef9d070f0d038708404494b044470102881016f5a7449f81e03c0e6147f47a080622380cf229dc182684c2a00e247e5c7983e3f03dcaf07d05f1f165430ddb98d0b4282ce3b))))) (bKA 0x17581614151444a223206761102116a2151e02c9dea2828b10e4c0b1d13c9dc6fe2de15e27abb7d3530570df28291de92526626f071f52893138789bf21fc7c77dbe0f47b3f3eb2c33823cb13c6da65b7c5279e42d4ce1c98f1141303955328219e28e79e9f8108a10a5f08bc14e7a248f0ef8f34e891c1d46ae47bb053b6502891e0248f8fb0d98cbee7b439451948a360931312bad7fb535b425832d2bcb4c460a46b595c88f62c4ea7b40ad278b3e7e383f03d69abf59619801a8e1a4269a3842f84e91ed839c91f4f365f841a58bfc47e20cf5c106bdff13e16773f49a4524b458f1c0a753e47a641f6a050f8988fd4cdae1c1610f5ce3e9e45792fc17efbc3c9cbf833823d0ce1373f0303fecce7c53cf213cb9fc2f931f190a2921a14803bc0409f8fe71f80cf1b47e84f04f80ec09f20208418077325228c861a913e2021fc143090088c39c4fc7f38fc0678da3f427827c07604f9010420803b9929146430d489f1010fe0a184804461cf7ddcbf17eefcb617bcb11ce410ee2b8ae6b9f6d90a499860e414281b0079b244d4640e504562163f3e7509fbf9afeb4a3973c0d8e009c185605de54702b34230c51baccf711c279aa00391e521c6b82608958820410985001c58732156d68c13f2d2d27f59a829d18015900a4a1a5b232217ea4a9e4643945fcbaf9f0ffbbf4c38b02ec003687d34e2cd8b560d8104fe217a27b0cc2630ed249f13dfbae91d7ccc7f304f33099bd3d24d04959aa54f210729a940f4039ea95278bca72bd21abe1a39bf806b20149c349609d1918733031323a087487e0d47a0d825208da0ca02aca214180504a351ca0298ac9c42f42f7941185a3712bc3a852f24f95a418d690a9c210a0f621c22c2161e07b8176f591f23e3cbc79f90f4d09d0bc81f51248bb10b3f58fcdaa227071121e10c03b46950a8cac925e57962418f90224bd7a6549d9f20001544e79bca8c95aa55598f940817839091089e01c8a26928544558924d345169585455f442040e64cc1a811380200650fba380bf7508214c23fa8430a8e92408818850140611888632ccf03d0e261ff291ea1c8132d90883288de320bc6f423a30930c0672258c87d294441c8a854309a91c3cb361bb134fba61018427932bb13c203102510405b83c7be089a894224b40118d82a04ab0ab0c300026b32a7aac99c64b1ea125182ed9aa22a08024381d0074dcdcabb51111277a7e4eae4bbcbd9d15084eb8a7881f3100c63177d0871f3f08de2f3f084479c89e840fef19b98d3e71f9c9a8d38fc2446009ece20884c77e809b9b95769644449de9f93ab92ef2f67454223af3cc80a0bce043484c610b79c2869e46b500a5f221733b242181cf125f))))) (d 93 (d 81 JC (d 88 (d 56 JJ (d 74 (d 90 (d 85 (uSQ 0x28fb1cc4f83b79fab2ac9f4785b05) (d 20 (bKA 0xe52570b55a862a008dcde7c3f8579c7c2c1e79e0f043efc7fe4fd0d06843dbae297c746b229feb6281486b86836c43cc10a3119d15c03c8d9a7af0871ad2b0fcfe112148918220819b0000901211135028a883900cd07c01de03b18898df1a9779cd9b1ce59964ecd97e78bdbb2a48eb4a1cf91be6b4da50a55c3f552a80c6a09ebe83909108a201c208b2a04a90d0e01191a04a448984ca91c4050485889042860e4d3b7a6f0a262859c3da79513b074664da5b23012c4512e208124381b80712be1e7c3f19eefd3170a229918f87a4c05389da8f469308c7d0cd7ff4842701700c6300cfc23860ca409d6219084038a40389e2614627998221042781e20ea749d9058a0a0bdef25889eba6e9939112e048bbb3f22442f4636403444ee818490e05a01f0320975f32705786c6f1f61865f40ee63f0004c2c32f1e86e42e5de1045994df24ee08b4ed51f8140822af3b9d49920448bab1f618d17536458c195468cd92b221ae7666ba9d1a58b359ce5d73e4290282ef82e134e801d084f1041121d0d803889d9cdc1ae13bef7c27078311cc469d2006e2e4463a88204d0d06801deab52fa2b4ef02b464523a04010104670ec0c26a5c2a00ed9052c3aa921448329054820badf5a1c458cc65ae5d1fb7277977c762f3039d8ed397e9ce38e9f66225fb789d3e421e47c77a6bab88447b512895e0bf5c874565af9067e7c4bcbd349858f2c161677b1c5c7966c3b95682920e5cd4db953e95d82c25ab1589b0d975ca272cf338a8c4bf843abc5309ed24ea1af5eaa3264eb1b5284a0f5bad5a943983127993250a5cad12563e71fc3dbe26f2e00e6697cbc64424650f4844afef258f778cdcc64f9c61e20df4b05c413e41e56f8c4599dbe93f073799451f85041cafe73d2ca48c42278b8cf2e8d9ccc33534d38ba1eaaf12e929e279084f8e339cacd431c96d9a870d3313a25c90bb93f28640859c8913f110953e78e89609a6ae8fc0e218d0b6cc9000e18842f84ca7de0cae2639289fba854252c8cf20104350b80c268602a00eb728225ebb59b35751e5af1defa3905c0ca5acc017a8435306a2972020602120a1b903f52f2f5dacd9aba8f2d78ef7d1c82e0472d6600bd421a983514b901030109050dc81fa971bfc3bff1df1dc1bf5dc3ba973166e386fc9d2587dcbb8e8e10dddd0baaf4580391612c27bb1131478992647a3ae4ba77e54f303d0a239189f0a0a04278e02650e47) (bKA 0x148382d56a2dab822829e67351fa0cb89178241f37c1f0147d917bf17791cc510a3a0a7835201fc022e41ce60180420b3cd11505315028f030c68746400ec4f045985fae2c2f04757f3662f160a047b7f402402b2a36902a3c5c60163cb6c47b6cf0820b6f0ebcbec6eae1880e42e05be3b0ec75fbebbcea101c610711092fd3aedc10881d62310ca656790601a1d12c03e4125b8156030ee779468600ed0d9b60d829f604a9426d9e03b852bfba0cdedbfa5c884d9e018d312989100c26f5a84848c89af0306820935f99a7edbcf7f0a78a674c2981b6dfd1f243dd32520a44302917c451b423e57522a4299a935218430a90114ccfde4b3dc683a4dc29a4b1dc44e3e14e90654e624752a4fb53b2996b829a592c885d55a5c62aa78f11993e3a341c3c340d6255fc040a120834d5d69c0ad7d905c6646c26823c409f8dc63cc70933cc2b5e1125c303ccf9bcc77de798be888d3c8afae158604698bb9b02605de01770e6d14e22e89312053da35e84480bb2653c3a68f2cf7229fbfde05bf53f88bc533a614c187cfb63bc0bb8de250d49117445d4c622f08bd77c2a5149a93f3ce45167e1c5fa728bf35f2c7d8b665e179f6941189691b28c797c6f5d9352a2c7a8f5101bd5d12e3223b37bccc136fd0436b80e2a93313134440a038da4d04be713402050372b98428220d8b0e362ce8411d9788399bd29a4b1dc44e3e14e90654e62472127da9d94cf40a6964b252aeaad2e31553c788cc9d6cfba891244299e81cc7df0aeeadb319eb0ee63f19ff5c0f496afd0bb362b81f49a595d9b38b3666ef66c99420448644a00e2b85e459bbe2ab871ca63e98a67eabcad731ac941e996b2bc3b361d6b7eeca626987a64e2431778258b73f39f4b671c3cde0f09a7c8514cb91aa4aa03480b09ecc0f6d00808dfec44eb11187c42052481818804a8a4a8884c804183a43e4a912f3d0f0cba5f1d1167968548c1a9f13300a2152013807323b))) (d 94 (bKA 0xa81ca00e22a4f6f4427c7066c180dd9fd448b3a548e46054b8b9ed42ac10c5d3842fdb9cfd0c39e09e0e6703813ef3d1c62735844564778e01697391fa1d289154880e7dd45dcfbe70c19b0604f79ebb3a022688207c4ac65eced1f0621145643871eb488584725fcb0ef8485cee173fefd2f998dc1008423bf7a0c5e586180d2e531504d3c9e44325e1d948fdf539dc2e4ff81fc6cc61b0b85d5ffa37bd80804cf27b3d1e423cbaec84422783d562125033a270077eadc5df93f163d18b0f7275e5ab00004dcb970ecf681013990c9cbad1a1d714011ff710c003c18d67408226120b8072875e73efbc3066c1813def9e1187162481f125156a785fa14b91290d5c78ea2ee7df38a0cd83027bcf3c101a18688207c4a465c9e142e0c588a4872d1ca07c45fb1fefe7f827e3f3fc3f55c67f92cd307c05f83c660998f4711e0f4016f43d6653c0f511e44e70e8f016c68864aa63240a1c420bb7f5afd797db3f37d3424f8f54987a332b847d2e686ae90adbbad1221) (bKA 0x382d71515c514011e73f561df02b0e6e0e04fbdf7fe08f02a27629c3e6371c2c28ce0e22fe274272203cff39fab0ef973707027defff01b81513b1431f11a95033f650511511101613a1e9082019c120038fe4624789b59e05f023b11c08f5e36793afc103309a0c42663401822a34fa2166534f12c8930bc9cbbfe2293f8b775038f1c0e276eaf9b805766753ae4b9e140b9b31dba4527b1c93ed769cf544c84f244a0c5242640a10808a1231310a0a789108c844eff32a323ec72f60faf32c264d4ed17b0d411371413a741864c402c00f48516c1141e3cfc6a59df48e3b8e13d7df7f847096273892a1f882c8a3ba628a9a2728d4610414342300753eb836be1dca5794674c118170eeb2bd01286421519bb264604178bb546ddc843fa3411a0fd01f9cff57877f1483e6f83e04fef7f7ff85e03a89f63b7e43ad49e3ac832048c2bc0e245c8903fd00c89d5224af2259ed884cbc8acc8b60567f32f45739a86c40148910630a444149e9c5ac2025014ff6304e0dc845b82ea6804f5d3e7cfd1062be0ac71ee1c13d7afc76057927c4fb4789f1445688f23cfe349fa11ce71420848745100e478f1f82ba8b8178b330b0702bd8ba3913339598bc18b99cae980d18989e2f21fc0f3226d8a25889ea05efc5c497d27a6c7c797b205e24bd92fb02f9d1be7db7e0687df9f175175175255e8454f360d4fbf9245241249ccee862490d0ce01ea283e3bf1fbc1e6b381e5f79bd06e2ce8625e42280e4462bcc28263d9e8c1bc115ec08a0cda34923b929922a69d068465bb45a0456d368fc6222bff6caca6c7f73732c707f78264cb25db30ee905193100a80389a8a0267fdaa5ee7f47860e08f09a2604fdc1dfbe07808500f65d936b381e2faf69f0036901409e739135fbb1115c0c28a291bb537be11414b1b052f1efa44c4a494bc3832fe57c7e53fc54874fbc88f9a5320a292f48f5a899222710c0dad60947d18c43cd5b96cc41b666b389fa24427ce347d928628a7f4453344f47f462462e9d0f65a8ec665231d91a19bdfda8a1bdf8bc29cd8fd8d97698be0a13e3231d914cd969d869b14d76a73173232713d111eb89525171415011e73f561df2e6e0e04fbdf7fe03702a2762863e10142a067ec60622fe2742b21f3cf543dcfac3bce78604f7bdfe03e044044a22421e474c1187e8211fc450e90eccb89bf90e235efe1bc0cd8d67ac35aaf186f25d0380cf8342f01e20710e64937b0c4be8695e33ef1131e3a0c52426420808a123090808108888a78f044efea2809f53ee7e8c2be5cdc1c09f6bf1c8e04bc49e89eb4dc7c200f2245ccbf9c1c7c353d9cce44876f9aedda7d760b7188066180609a1e2b723a39c760016839966599fb6f2c67e819a68cedb2243af124b))) (d 17 (d 4 (uSy 0x16f17e28be16d2d85f29fadb570862bf0d5840821655480199a0f7008bf9cd52a9) (uC8 0x1fd3fa7f8faf8fa7f8fd939f938a3091838411808f7a18f08093fb38a91)) JQ))) (bKA 0x2a28021c0a17f1e2e0ff830f4f017c7a3ff1fc0d7ccd0443f10017a13d608c089bff907a424868644500e382c3f8e3c1fc30e9c07c747f8fc09126bd07c2013d584c112a48b321d21bc671f8c707e30d301e347f1f00825741e00996c8508648790b637bf18e0fc21a603c68fe3e0104ae83c00374d90a27a43c85b17eeb8142fe3c5c1ff061e9e02f8f47fe3f81af99a0887e0004f427ac1181137ff21348490d0c88a01c70587f1c783f861d380f8e8ff1f81224d7a0f80037ab098225491664424378cefc6383f186980f1a3f8f80412ba0f2272d90a10c91121645f1f8c707e10d301e347f1f00825741e48e9b2144f48890b22bd922942ac42ce8c586f1c3a7160d37d3efa94e60c904f6bd408476015c4f1c6ad2664c619a349e931284e1a03c9d33a040a3d26cfccbea17618c4710fe91046044a534b72840920612f21c00861f8d1221))) (bKA 0x2aa883822a2838faf37dc6f38df17de3d8e56cad804e7e9b758a48842b9af950bd381d0530a666a6481425054145e9e82404442144cf161c293f8fc217672fc5f478f84a78d9ea11f916c655170aa63d2f9e102cb0ebcb88f3812be14fa8d0b828914784e01c71e147839032a80802010820124451e221191c2297ec4833f4f3f330ef13e1c9c2784f04e07de0c27e49c1f964d91e35e57c5887c29de220cb783bf4fbfcc1df13f7c748c13e13e2309fb380e39ca729da741d4f57388e3cd53110657a7ded761b0a1cd96c4e6700857c886027a87039114705601c4d45019d70dcb06ef977341a95218c84fa7ae48a084929f289dc7be31e1bc3366de58078e8581909fa7e244041848a482f00e382d3ef6bb0d850e6cb6273380435e60271b059e056122582c60e445261b007781f9ebd17e6e74b978b8bb0f1095f1977e0b170610a8f0b0038dfdf9df8e7fe1df39d3cba6b03be0ef8d6123dac058ddcbbb7742eabd5d612c6ee1dc5d8851cd0b8a001ef7ce79e1c25ce5c4d9c095f0a7d463dc1448a3c2700e26a05a8328e619b7940111c17d1efeac2fe3d8bf6fec5e0befd48e1448fb045e1c6470fc45f0f818aa42f220c9f58791dfd183f876f57f6e1e6eb60236c82e002228662e87404512810de4b8e3161635b357833546cae232bcb1b11bafa019a7f4771a30248432e44887ab986d23df267be0eeb3db23db19fef3ebc9dd4ba6b1162fd29db3ab9793939191a9ab58cb1bc4419f34385c65c59383b73739e5a3a6023c5d5553f6e45e15487ba5c2f1f37dfecfa5c2f9045729bf90b31ae579047e926008990cc37ac0f6ffc78c645f9a4c5f640f6e40d27a828ac8a22cd88994887f88bb1c8808fa9287fcb888951fe6ad120467df5f25a7a7468b6f59b0a60915806e96407c4278ee3d))) h (by decide +kernel)
private def bKB:=tree85 d (fun i=>[JC,JA,JL,JQ,JG,Jf,Jg,Jh,JW,Ji,Jj,Jk,JY,JX,Jl,JD,Jm,JN,JS,Jn,Jo,Jp,Jq,Jr,JZ,Js,Jc,Jd,Je].getD i JC) (fun i=>[(uBc),(uF4),(uU9),(uBE),((fun t=>jU (t%268435456) (t >>> 28))),(uL6),(uPm),(uHs),(uAV),(uNx),(uSE),(uGk),(uU2),(uIX),(uDP),(uBo),(uHt),(s 5 7 15),(uE3),(uLI),(uBJ),(uZI),(uIu),(uDL),(uD6),(uFX),(uGv),(uSx),(uDN),(uFY),(uQ0),(s 4 12 22),(uM5),(uCZ),(uMM),(uGW),(uDO),(uEP),(uBz),(uDs),(uSj),(uC0),(uG8),(uHh),(uDp),(uLR),(uCr),(uZx),(uOL),(uIm),(uS2),(uLJ),(uGR),(uDv),(uKG),(uKv),(uJK),(uAX),(uC6),(uMa),(uLB),(uFG),(uHk),(uDY),(uDq),(uJk),(uAv),(uD5),(uBK),(uBA),(uCz),(uXX),(uA9),(uEZ),(uE9),(uA5),(uNR),(uRm),(uEY),(uIM),(uRj),(uJd),(uHz),(uP2),(uSk),(uH6),(uG7),(uCI),(uKD),(uLA),(uLL),(uN5),(uDC),(uDn),(uPH),(uDt),(uGb),(uI4),(uC5),(uTm),(uCJ),(uMR),(uCY),(uJ2),(uGp),(uVR),(uAn),(uIO),(uEI),(uSI),(uFz),(uMq),(s 3 14 31),(uJu),(uHH),(uIk),(uS7),(uAo),(uJG),(uES),(uDk),(uMj),(uJ3),(uTl),(uCk),(uPA),(uTh),(uGo),(uMP),(uN2),(uJn),(uK0),(uIr),(uAd)].getD i (uBc)) (uBc) 7 5 8
private theorem uCqk {c:Context} (h:known c (follow (follow (follow (follow uABX.get 55 true) 79 true) 83 true) 23 true)) : False :=
 Gap74.udp (d 93 (d 81 JC (d 102 (bKB 0x2a25859c08a506a1a0283a38b46e8d7e310e48b066cd8b2f0f1932689123b27e6499124e45c9127f21c8473257208a506a17534da68e989671d095d5d0d464a4b38f755ba4c9509eebf4106012940e4138eb09b4d1a312ce3a12baba9c949499d873ab2f0efac830094906609dc08a506a1a0283a382c8dc8d7e310e78b066cd8b17878c99344888ec4fc9a190b92227f21b83f32568084688d7810988063082f0c108a21e747e41444c4c2904e46808a8ef1fb208422fb36043f1278fc41b06e51eeec4041016f0c572049f1fc20d82f22941a382c3cfd98f99efd63d83c780223ee86b38a0a86260c21428168276278ca13c23e1c5e87e2fe11e08e9891c0bf5fea3d91c2047d07ef987d7423ce3cc8e91227b10819a9b134139ff875fc46298da04f83fd5604f98caf9827ec9f0b82e6c819ecaf6f1fa4f0083c21e31a93e9725c9e888a807df5cf0f359c7cf26f879ac000fc8f483ec9f387e8413a42d02e3c3f1867867efe8f1960006a0f69e492c8a790427a21580f1255a02008421210928a8325168a20d8070a39) (d 74 (d 68 (d 96 (d 56 (bKB 0x4b53d7ab19b98c9f389e769cc92f54d283c17e82a04bde4c3d210889bd38be8662444e6741f0ae14d533e258dca6823aef724bfb019a2b2af842309e07) (d 86 (bKB 0xa8226e3c6db153aef495271e88a3307bf59af6332a60ca3144a286231499ca466e89070121911c13d0140d4947d1cef48c772fc476fc3fbde472dd727f4a31cc55458bf3f23d2f248781dc7058db17b79c33c357cd02191c1105e5681474f14213de410468643204fb62f583ce19e1abe68108fa3ceda78a109ef21286fdb17b79c33c357cd02191c1105e5e81074f1467790a433a50a0d) (bKB 0x86b0962242ef3bb673fb19396eca39e11e8ae47c4ed1a4ad892ded144b7ad451e3112a69edfbba22157a8a02872382c2fbdf87d2e3f5a3eb1c273e87f23610469e3ac48d3a9359726905c209d9a1e14f27bdf87d2e3f745dc0f0f9f87f26c4234f1745c7d2e8f73f90b884ebd0e4a3ebbdf91d563f751dc0f279e7c7f0f6c4239f454e5b153ae5d27d0b8935a3b687c4fc884a1fa90c1694d0465b6e6a382481a3446557f042726e9428b5e545004316bcdfbde7fd77a397ac08b6a40015122c7ed1e4a88564bf16bcdfbde7fd77a397ac08b6a68a89163f68f25842924e384f1904e8d0c81b24450934e9c919620f11fca5b9e984b09e32cec786240af1c0c3850e74eb11105102150c413856a39495011413e37c906ef9777c199422068d3a8fa28210917220e17542fbc2a3a087959b416030aac3edcd601008948a201a801b06c15b3156412090804b0112487a9ca37621802030f005ccbe7331a06c31289586ac062058c4b10c483bb3c01a008303b4086c018e00e1042b611da3b09d99eb9a820b0e11131e81a8de88843fc2dae149ee42420c3454a04818518603809c21767ffb2eedff3340d20d5eeae45d9b8df21cc3161e7c111803250c9fe43a1ee593f7facdbbf6340d40ef34b2592b19f41ed9c6c0d2782ca0d7b20e035281e027a828b2c8a062382c591eae91eb94e041192bdd1052e8a8f4927e2128ef3179fdef54715315c01370813f10411b0d08813d91eae91eb94e041192bdd104ff929f4cf884639c22806be7edfdf87d7f8e3f11cd40db806953f1454480132442d1be441c82cdafb0c3c22966418e58b79b3244f104e2058b64ad1c00562198d731cd5fc059161f9cd0c45d7f47bcd24f3f16f1db5d1c01510c0679e11ce6615741f02752da363a2ceb773550252251a988a62d8aa8089aaab38454888431e596d065df6425acca0d358ea0a213212487e0c2088108f88542fd79f596ac1885e9592c562c5bdb73ba2a8a5c7a20619411ea050c843616e75ad7d65fe148467a4fa2caa528c51be93a97a2138afa0081c167f1962fd69b03e35c717ef0d71f020aaed22c124a3cb6da0b841baa9071919f0fc13abe59b0ffb69d815cb4138138ffa1392b86e1225ebda33a1cd933e6dbb44b9226fd04e84908cf89a09efe1c9c4fe9d33817c3af8f89fdf87ae478141535ce9e8a7bcd89db3a0ae40240014e686424a467c4f04e4497af817df16bdf7c59ab10626197c4c5a2eb0052140a75fb9f9343017832f0f09f9f0751f934b31130117360117191351015367b2610f84f8e0b654cf8488d259b063974de4083012a036382d99050413e085e25c883a598860684bd312482ad72147041a11ea44aeb39192b1765d1c48edddf37573348846505c5d8d5d40011fc43510eab59e8d0c65a31a0d31de40823934928a142d3c2867a21687f0a5d))) (d 56 (bKB 0xaea0a80891a9f90f8843d08c5df47845d2bcc52f52d51094b3c10a4ef388e2b109c235ae8ea5fb0267abc21015f7a09) (d 87 JD (d 98 (d 99 (bKB 0x1514010e59cde5991850241e10208146160d827281bbc7bcf39e1813dcf5987a0d113790788c8d74f8554fc4d0890ccc78e0b75f657ef7cf3e1c0deefae6c89121b7c4bc71224e4f4712753ca922c368d487a65cdddbdc79cf0c07ec7ad82083de22e331723e35d3c50860f43e43331fddefdef9e7c381bddf5cd9122436f8978e64e51475e9e54a78da3521b9871c167ad2fbf43cadbe73d209b10f1b67a89afc5884f09cbf841b45d2be3c224c63a5c8f0ae325d9780044e8b79e5a7e8e10c4e06803dcab77f00430e469c65b0017913b9ee8300c446bd84e11b1007c1009e023ac2782cc46a8c4492ee775bf12e3035c3754097c0db1f64e449b9219928560d426c43851cb3021d16f0a13) (bKB 0x521454500bbded62a2f0c99f9a43e150aa64d9761bc1cc8ac448c01046048e87ed526091084447d889093c705899a5fa6ea3ef8f698178928adbb171f771172d32f5b797eade88a45a05a6c8a7c544d25c1e4cbe76288a5c5a8ba9c24431248706704e45fc2f4fe37f93c3f4fcdf53cb4e13d3f5f7e679d30b4ee607939ee4dc9f97f995bf722224746a752a3274fbc022b1bb8b0cc7ce333797dde9d7e840fa31138e3c436992ae113e5c14e291290fa3d27a67479e3d9cc58a9f0fc438faf10e59cbd4fc9eafc9182122e05cd909f040380855939cf4425c5dd8aa8fc28b0e5054041a31b3f1287e031e8c0f126fe710a563c90bc5c17106c8a2cc8648dcd1c5a7edf9cf0c07d7f3c20b34704c791f86c854405b21e43019e163ad7a31f9f67c4edf1e253cd82273bad6a3468cc9ab752378cb9a34e643a45f41501074769fc3261fc30e3cc38f064dfe3302852abf384d7da12e29dc88c21c047ce1f6d23eafc270bf45cf605c2f393bf9d246d11b10f2f4dc8bd0e9174ccc50f113cd0af556b7465f9f395c786de3fe1799c0c4fc3ab4ea2d166cb458f54b2434ea92fe2cb96ccd224a1fbc0e1ca8a0083abf391f2fc1f05cf605c2f393bf9d24b97274cbd173b3e917490fe78e8fd0f50b9cafc711f17e04c0bb602e0bc74bf9e891752785ebaa6e4978c0edc8fc87483c896b2046ce124665324232e6b64c20d3f95d1d54fc73842c40f7abd3e8c8f3e7378a7d8c7d6233397a7ebcb880f22232c9ae8756b923e111e84420f3c9e3e32261ff0b51401093f182183f086980f1a3f9e104ae83c890a8d90a12c9152179f792bf8f050138bf917b701782f8f4bfcf5252f351278532f9368f5f6f2555256f24291104f9c13ebef9d00187e12a95ce705c6859553ea290a8f721e4fa8a878d042a8a440084b0ac7888947bc2d450040e238cb6bf4028bf6c7d8b05ebdfc7a0912b565e7e0f63e5ea822e48cd92ac3887c11c8a392bf480a2fd58f5858b97bf8ea048496aee3e03ce7ee4a045c4886ec541c4403ce39d18fd7e73c5f840b9ec0b85e7277f3a4972ec997c68d8fc8bf3071fc73d17a1f1df57bf30843f72781e64dfce2129d03d87aa362e0b8b0ac654450c89f8e11689c73e4cd979eea1db069c5972f0f79bb204d19381ee3cd3b92f8001b4081787e75cebae8c7cfe788f78fe39e5e3ee9a0190ddb7647e09a0827643139e257abd49a322f3f4cb98d0762c7f188b3a65f41eaf41e889111b334663d5d11ab57259f1117330204f827a37722d1c70a1d415010393cefe1e3f0798fc607aefe710b2e5cf40fb49cfa5017108984e1ee0ba1c9bf379dfdc3f3863d863977f384132e5cf23a689c7c9201705cd86e2ef05d0e8a78e57cf0fc3cfe21f843c10e7e6043843c3c9c3f9d0482ec7b64ab8da3c10fbb47a73d205f02f8c1562b5da30e8ae6ddf3dfb7e058cf0c07d7f3c20b3c4b8cc792e3513c5170cb22e43219e14708915d17d7425c551c19930c52d55d99922655a3e48fd8a568e6419bc43735fb579343eb4c93e44e11e463eb1194cbc4f5e5c407911197e7a61753a4cfae534223d0884443843ae43a299a716af431d7611b8a48f0731787165a4af51216112081263f266707162151518818df1110cfc98a53)) (bKB 0x2f282a0a1e664f9fbbf9f3f0f023dbfb72b1f0343231d35031b0c0108913131f171f9a5c4e44252e382d8a8e254773c019e180fb3da686010d18088b08094982a24284278d20c2343c1f027c5478a3b9e20cf0c07d9ed34300868c004584220c151214213c690611a1e0f01398a8f14773c019e180fb3da686010d18008b080d41a2a2428ce3486aa3c2910e0b09fb0e3685b30c5bac3e8297c0d0d262ca348d65a5f40c867de903606c5b13610e8e7027187306404458ee923646d3c088c2a1ce63c592a4e9b863e698a273ad47db0d4cd2f39e0ab28f6a050144ea3a45a7823cf92642824411c65daa1485274245c4ff7e78e662b1b1767ec446967dd478bd353b17b3f0686785ad41c0e2b2588e8ea171718868122ed7d51cccb22b1b731347b3b1b087817811b50119b587a1221b11c731f6507333100101f5138177511053b8754110e0b097e795f9f73f3cefc466bc2b8f56f15c71a7af36ae02004183506499d4f256421690393820933d5ead5d042084ca6329ae9128cc9be5fb2bf773f3e77e5782b9ab78570e34faf657008008183283128b29e23298007270a2d57abab90410413298653a91245f4cf7eff37fe7b3f1f03ccdf078469ef9ce4780401086418fa60a40041ce89f573c82540c2074c122625f9ecfdf7cfb79e0e6be1c393fcf89d1cdc809a681bc375eaf0007eee1dead90f52b85921d))))) (d 56 (bKB 0xa0aea80813e2307c02901c51f4fa8ae391c0c26a5c4490954fc10af69788e2b109c235ae8ea5f98812004d57842253e09) (d 87 JD (d 4 (d 103 Jn (d 96 (bKB 0xa896285a382c69fde337118f4be72620da7094b934aa7c85c4275a152ef24fbc58cdcc69f393106c2b031d065f10b883600ad041121a0c4139a7f78cdc463d2f9c988369c252e54944f90b8cd6852bbe1b1280a0bc9c24dfbe8309fb87575b95c11e13e7fa3878d2681153ce6b453ca12fd29dcc7a05df22bf1c0e4e94525ce382ce4e92f7cb3aaeb4cb1c71e4caf1268840dd3d11992e9168f45d905c206c824da202df5c9ccfd7b9c7a87ab432b170f1fb10f864d244846e676ae9c48edc9c7a4bbc88b8908da4249351356bdf1c6aefe787f27637cd9339b02f0fed3c6faf4312226717f4e320cb894566a5649493e42469c89ab3c5888704c65db3a4b99d83d0868fa73a87e114041464dfe3da325e2289b209a43929ed1257ab581e8195a1356803f032602051ec84760e4262217027a28b1885908ba4838082c902d694404a808302122c7a0221cfaf77864c77e32a87e293efc63cc0fdf21e4a8d13c349c0d1323a47ac9390f95f8f36c77bf9b350fe9d23a70f0ae7c43fc83e7568f7c9923bf313e72d2677ec687eadc8af0c7f933cfca59aed871f60c797d75c79f86ad5cf9e647903f657c93b7f843d08f447280a1c8b7cb7e3dfba4e07984e30de4e2620bc22d122438fa140b88271a866a9ea910b202fbe788f18ce624638098e8f1960008f9fe608dae4109e88627dc70fa9d1de7711bc3fe667b098dd5ffa278994c08044713dffd4ecf5991088c7038cc44555f44a281c8b81b9796990f61e03cc05e69d1f5185a3604e369566708384d4c06a09e81f2dfd87ee9381e6518c379389882f08b46890c3e8502e198d43254e50553cd8631634063c3c6bc40410da120a1c0c34520158270a35) (bKB 0x515140ee5dde9857cf3e1c0776bf82643e09b5a886885d24c47a2d1001447a21033532200271c16c06d51f3050d2731631034d347a040083043f19e21421840bcfb9811ba3e708f1d4e64c632f5a3d020041831c7149e350a10c2064cbcb03691e6106921d8901c804cd347a080c1300cf229dc18268603304e17187282a05bf95f7f6fe43da01e07cc113fcf496c43c663e46668e92a929e3a43531f5428b3023ad09e31b9ee6c4edf1e293cb84273bad6a346ccc28f3267d48de32e68d787ec9cb020eb721ef1c7bbac730cee443b26e0439ad73badcb32409025cd725cab06ccb1acfdb129e905409065d05663f41507f15f7f541fcf321c07d527f9e48b31e0cc7c90c28e48a9671d21a3170bb02dd35b46239e7561bf1e229f271c051f61d3421c747367471e9272b4e9223c72e7762330f1c16a0a87df77bf7be79f0e06f77d736448953e25e39939351ccaf95245a91690e1078567815e85fc79af1b3ce6645c6617b6cf22fd98f4613047a16091dea62fd6a67600b4d05b0d44043c87114d83d4500f7bbb7b8f39e180fd8f5b0416788b8cc5c8d8dfc5086c86c86263c7c14ddfe23723af1e2b3863178ebc78be29203c1228561e1db27c9004d246c26420648784804e16a2836f77bef79cf0c0dddeb34821b12e33264d8da4714672642e5fe21e091d1dfad22de465b0c78a790c230b4bc65b1c78cfc411936649258892d578754b53ad46408266599622b2f70a2b))) (d 97 (bKB 0x8616a81cb422c8a7eabb3b276513e7709667425828f2b48d7b7e7f2c3f87f5364ed5b2c3356af2cbf97f6da3b418e9141dbd00ab3619f7f4a3ca0a3a4c22fe7a47f02c94fd4151488d8888c0a95c4adbd487aebec549584b4ec4bc799c3c0c1b5f34445a2cb004054cb4fed5c492d7084853e443f74e4fcee0a969616166e9e6e567f3c28af0aca702fca76410abc5af90905521db9f285d9bf4e4f7310399c0e0743a1cfae423f0fac3c045e5843f9c0d24a14ad0fe4fe02bf24b92bcf135cb8ff39ef858dfd5a585859fa39fbc0bc11116c9c8fc45d7a19cf8cccaacfa19c93c1140fe1152ac99678a4e3ed0a0de18de556006c44d113404d006c0108086156111042d804d118a062da6804d40074940006e8116f106c21354d001b686dd4005000e7446d70e47f46bf84668866998661181e5fa4e88f06086082b5d668f1a304a3e46462e811946a8f28f11f22737f3d1cf27d3bed054faa628928f8ed00413d008dbb8562221ca0fc3bf9cd0c3051fd87b175ac23e21c26945c8780f400ba8028200f90711a9c0f813875dbca879d0cf2b8647e179313b0440a195bcd23b88080428000a0dcf8348a5b2b121109804c1082819e1341385923dbe318521091ced623000ce5f0e927959144aab2b0b216b6f1f97cd0c3048e7bcb585f10ae2695727b0053c6800a080f90c1b39154500dce791285b0ec5187df9fa7043e81798766f43efd8bdb2b55f55189b989a220e26b5f52a323731dafd5520a51cf4c8bcd7d263fc28b74999d83030a5ddae06469c05288496821c434da94d682978bc43c6ae1773cf233771472fb3830fb0dc07737b45eeef4bed51c77389b1bfe26dafd6a396e6078ddd5f78fb45305347f4e429068706104f51405026fce84f703f20a7798029c0abc3e903f613745804dc05bc286ca09bc021d2836aae168c621df21376781e570b28c932b38ce025721863442388271c1613cd59efdc9e07a84210ecfc28488105c989c252934c48a25f0b884e5d0e9a7bf3af6fce980f39bf79e210a3d69a38f39f8a109e5c856d1d7cd39efdc9e07a84630dcfc68598105cb89c2637189345be17199743737e44382c748798eb69ec25b8f84de7985e0186c4380e3f8d27c56578180629e563ea6a8b821a6cb79184630020054212603422e8270ebaf5ddf2bc331fc2f3319da1181619ade748f7180a028a2008a26e9fe2698a6d9ac64290a440104093222933f19f7d31591b8ad9b3f0b115dadd178b2b020221553fd3714615db224f7150710fd9bd90a3d) (bKB 0x2d8a2a2804fe8e0ffcbcde0f013f5ffc711e0667109ed68f1f848a60f138bd3d6274391d439988584487ef87ae5ce291bf04cc917195cd33fa14c1b8133b95d0b226e8a18d1606893f41d3160c4cd2211a834c6a3028022c3ef0b815140382c68d27e1243f2063c863824dfc7c041257c7c4d1d40b840de2c421a3e72a3757e59517e78b2760bcb277f1b8244955979e6a5191c45c911bf320ad0f023da3457e29517e12963d4582f149dfc67e12250acbcf25b1191c45c9398be3087c11c7058ead1f9b1e1bcb3e0c5aefbc81022acc19209fc82820c502e12f1fa27e388f42fc6e507cc663dc460b86eb07eb64411a5b9ce5612e15aae13a390f468088691adb93e2293df17f2e479dc33f279ce07891f73faf8ee0190645a3e613d88f41ac810140a479ec051111eb8522a033309fe8260826ff7c3a620981ed338904b388210853a4c3a86eb0a90e1e7898382739a4d1e984e26df4ccb7408ec9542cc47810d6ce288284d0d87009e58a7ee26d99f997b799391f113b310541e78f4151abdfc2f543f8a1d7971e0bd37fadd59a83ea4c12550dc97767a741ba1c3bf0b16b39124c5d2d1891b76f36ae5514e2460b64ad9c080c21707fa8a02815b29fb9bf22d0580a7816937e8a9ab120f00966985204304409fd08231c45a8500a409fc41cb520b39a1a158138e0b57c9bee3fcda5809b8b48ff4056c15c8fb8222208f6a360a20fa44c3bc03e908f36aa0a44a444c1f641ad05900cf0b809cfe6fde7e74c06f1a67e80f60f92bc041066d1c110ae8a602b2179d5048508615c846824406744c04f8f2cfba7f369602ce2d29fd018b05724ae0888829da8d82884a94311f012a4284daa8291292789590834164343a2d8272217167432cc801400eb990e3111452593d1f519d40a05fd90a2d)))))) (bKB 0x110d70a0a82808fa34fe187fdb87ab8b813d77fe7978f11c29798f29359f800618859593a72bf9af910d87fa35f3dfdb0eac58b2eff3972e88ba8f34044b9a42449a727eaa886aefc23e8dfe787f6e1eae2e1e5dfe7978f5f6e4e65ee967e04ae16564eceecfa523443f2af9c382cb4fe8dfcf7f7c3ab1e3c1937f9cb933466d4f85224bd2104897225c40a32e68d398a22427e4fe46fe70fdb0eac587177f3971324447627e4d0c85c9113f90ce0fda7f46fe7bfbe1d58f1e0c9bfce5c99a336a7c29125e9882449912e2051973666288505e685c1f81634c757f47bd5f3080480045415dfc109207d054041c8df987c6286a8a18bbf32c3f8a2e48c9e516092dec91885f01ce477d307cd065428357d31695495f8a38b3c9224287fe1717a1e220a841f7a94aa21a547a41044c402204e1b)))) (bKB 0x28af2a28388e0b6978ca1bdbf04f8dd0bcc79e6fcde3e1384f44e98003ebcd9a32e4c99b25fdc102f0f517e57de3c7fdbfb03c3e60b9e019e523ed67279cd884e90aa17e10a1d4150102cc8dfb0f98de2ef8f468b3e95a3e253e12882213967da14705b4bc544c740bf1fe5f07f82fa2fb3b3fd5c42174180c4e4b10897c04907b2425d10286190ca412568892e5f286f7c9f1f42f31e0fee3c3e72f8f84e0bd13a6003d75fc7b2c97cf61a308261976420648704904f942f3afc7eedbf2b387cc2e700658fc564b2586cd028158cb61830c50c06e09f0c90225)) h (by decide +kernel)
theorem uCl4 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37:ℤ}
 (r0:bZBg x23 x12)
 (r1:bZAz x23 x12)
 (r2:bZAt x24 x12)
 (r3:bZF8 x24 x34 x23)
 (r4:bZCW x24 x12 x34 x23)
 (r5:0<=x26)
 (r6:bZGJ x26 x34 x12 x10)
 (r7:bZx x26 x34 x12 x10)
 (r8:bZBg x26 x18)
 (r9:bZGw x27 x23)
 (r10:bZGG x27 x23 x10 x21)
 (r11:bZEd x27 x23 x10 x21)
 (r12:bZBf x28 x10)
 (r13:bZBf x28 x27)
 (r14:bZCX x28 x10 x27)
 (r15:0<=x29+x37+x4)
 (r16:0<=x29+x20+x5)
 (r17:bZAV x29 x37 x4 x20 x5)
 (r18:bZMF x30 x32 x37)
 (r19:0<=x30+x0+4*x5)
 (r20:bZBz x30 x32 x37 x0 x5)
 (r21:0<=x25)
 (r22:bZGJ x25 x34 x12 x21)
 (r23:bZx x25 x34 x12 x21)
 (r24:bZBg x25 x13)
 (r25:bZGk x4 x5 x14)
 (r26:bZFC x4 x5 x15)
 (r27:bZNN x4 x5 x15)
 (r28:bZDj x20 x16)
 (r29:bZDj x10 x17)
 (r30:bZAf x10 x17)
 (r31:0<=x10)
 (r32:0<=x21)
 (r33:bZE2 x10 x21 x31 x35)
 (r34:bZCB x10 x21 x31 x35)
 (r35:bZAy x34 x31 x19)
 (r36:bZBM x34 x31 x19)
 (r37:0<=x23)
 (r38:bZAz x23 x34)
 (r39:bZE8 x12 x22)
 (r40:0<=x35)
 (r41:bZDk x35)
 (r42:0<=x0)
 (r43:0<=1+(-1)*x0)
 (r44:0<=x37)
 (r45:bZCa x31 x11 x0)
 (r46:bZEv x31 x11 x0)
 (r47:bZAy x3 x11 x20)
 (r48:bZBM x3 x11 x20)
 (r49:bZBO x34 x23 x12 x10 x4)
 (r50:bZBM x24 x10 x4)
 (r51:bZCr x31 x19 x10 x4 x18 x3)
 (r52:bZBf x32 x28)
 (r53:bZAt x32 x28)
 (r54:bZHR x32 x5)
 (r55:bZBI x33 x29)
 (r56:bZEY x33 x30)
 (r57:0<=x19)
 (r58:0<=x20)
 (r59:0<=x5+x22)
 (r60:bZEn x19 x23 x10 x3)
 (r61:0<=x36)
 (r62:bZES x7 x22 x10 x4)
 (r63:bZDu x7 x22 x10 x4)
 (r64:bZBn x6 x31 x19 x5 x10 x4)
 (r65:bZB9 x9 x31 x19 x36 x10 x4)
 (r66:bZFU x9 x31 x19 x36 x10 x4)
 (r67:bZBs x7 x8)
 (r68:bZAE x8 x6 x9)
 (r69:bZAt x11 x1)
 (r70:0<=x1+x11)
 (r71:bZPb x19 x4 x13 x1)
 (r72:bZJz x4 x5 x14)
 (r73:0<=(-8)*x15+x2)
 (r74:bZCV x1 x11 x19 x37 x20 x36)
 (r75:bZD5 x19 x37 x1 x11 x20 x36)
 (r76:bZD5 x20 x36 x1 x11 x19 x37)
 (r77:bZAz x20 x16)
 (r78:bZI9 x22 x33 x11 x17 x1 x5 x2)
 (r79:bZV x17)
 (r80:(0<=(-1)*x10+x31+(-1)*x9+x19+x36+(-1)*x4+x15\/0<=-1+x10+(-1)*x31+x9+(-1)*x19+(-1)*x36+x4+(-1)*x15))
 (r81:bZV x11)
 (r82:(0<=-1+2*x23+x12+(-1)*x27+x10+(-1)*x21+(-1)*x17\/0<=(-2)*x23+(-1)*x12+x27+(-1)*x10+x21+x17))
 (r83:bZBP x25 x13)
 (r84:bZEW x14 x15)
 (r85:(0<=(-1)*x12+(-1)*x26+x34+(-1)*x10+(-1)*x14+x15+(-1)*x16\/0<=-1+x12+x26+(-1)*x34+x10+x14+(-1)*x15+x16))
 (r86:(0<=-1+(-1)*x17+(-2)*x36+(-1)*x7+(-1)*x4+(-2)*x14+2*x15+(-1)*x20+(-1)*x16+(-1)*x11+x1\/0<=x17+2*x36+x7+x4+2*x14+(-2)*x15+x20+x16+x11+(-1)*x1))
 (r87:bZGS x17 x21 x31)
 (r88:(0<=-1+(-1)*x12+(-1)*x5+(-1)*x20+(-1)*x17+(-1)*x15+x37\/0<=x12+x5+x20+x17+x15+(-1)*x37))
 (r89:(0<=-1+(-1)*x21+(-2)*x17+2*x31+x35+(-1)*x11+x5+(-1)*x1+x15+x33\/0<=x21+2*x17+(-2)*x31+(-1)*x35+x11+(-1)*x5+x1+(-1)*x15+(-1)*x33))
 (r90:bZL7 x12 x17 x31 x19 x3 x5)
 (r91:(0<=-1+(-3)*x23+(-1)*x12+(-4)*x5+(-1)*x22+x7+x10+2*x4\/0<=3*x23+x12+4*x5+x22+(-1)*x7+(-1)*x10+(-2)*x4))
 (r92:(0<=-1+(-1)*x17+(-1)*x11+(-1)*x20+(-2)*x5+(-1)*x22+(-2)*x14\/0<=x17+x11+x20+2*x5+x22+2*x14))
 (r93:(0<=x5+x7+x10+2*x4+4*x15+2*x20+(-1)*x16+x11+x17+x36\/0<=-1+(-1)*x5+(-1)*x7+(-1)*x10+(-2)*x4+(-4)*x15+(-2)*x20+x16+(-1)*x11+(-1)*x17+(-1)*x36))
 (r94:bZB4 x18)
 (r95:(0<=-1+(-1)*x34+(-1)*x19+x23+(-1)*x11+x4\/0<=x34+x19+(-1)*x23+x11+(-1)*x4))
 (r96:(0<=-1+x23+(-2)*x12+(-1)*x25+x34+x10+(-2)*x31+(-2)*x19+(-2)*x37+(-1)*x11\/0<=(-1)*x23+2*x12+x25+(-1)*x34+(-1)*x10+2*x31+2*x19+2*x37+x11))
 (r97:(0<=-1+x23+(-2)*x12+x20+x16+(-1)*x17+x11+(-1)*x3+(-1)*x4+x22+(-1)*x7+(-1)*x14+2*x15\/0<=(-1)*x23+2*x12+(-1)*x20+(-1)*x16+x17+(-1)*x11+x3+x4+(-1)*x22+x7+x14+(-2)*x15))
 (r98:(0<=-1+x34+x12+(-1)*x22+x0+x20+x7+(-1)*x14+(-1)*x16+(-2)*x37+(-1)*x23\/0<=(-1)*x34+(-1)*x12+x22+(-1)*x0+(-1)*x20+(-1)*x7+x14+x16+2*x37+x23))
 (r99:(0<=-1+x34+x10+(-2)*x22+4*x4+(-2)*x5+2*x7+(-2)*x14+(-1)*x23+(-2)*x15\/0<=(-1)*x34+(-1)*x10+2*x22+(-4)*x4+2*x5+(-2)*x7+2*x14+x23+2*x15))
 (r100:(0<=x12+(-1)*x4+x5+x14+x15\/0<=-1+(-1)*x12+x4+(-1)*x5+(-1)*x14+(-1)*x15))
 (r101:bZNY x14 x15 x16)
 (r102:(0<=x4+(-1)*x19+3*x15+x1+(-1)*x37\/0<=-1+(-1)*x4+x19+(-3)*x15+(-1)*x1+x37))
 (r103:bZCu x17 x4)
 : False := by
 have r:present (jYj x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37) uABX:=⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨r16,⟨r17,r18⟩⟩⟩,⟨⟨r19,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,r25⟩⟩⟩⟩⟩,⟨⟨⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨r30,r31⟩⟩⟩,⟨⟨r32,⟨r33,r34⟩⟩,⟨⟨r35,r36⟩,⟨r37,r38⟩⟩⟩⟩,⟨⟨⟨r39,⟨r40,r41⟩⟩,⟨r42,⟨r43,r44⟩⟩⟩,⟨⟨r45,⟨r46,r47⟩⟩,⟨⟨r48,r49⟩,⟨r50,r51⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r52,⟨r53,r54⟩⟩,⟨r55,⟨r56,r57⟩⟩⟩,⟨⟨r58,⟨r59,r60⟩⟩,⟨⟨r61,r62⟩,⟨r63,r64⟩⟩⟩⟩,⟨⟨⟨r65,⟨r66,r67⟩⟩,⟨r68,⟨r69,r70⟩⟩⟩,⟨⟨r71,⟨r72,r73⟩⟩,⟨⟨r74,r75⟩,⟨r76,r77⟩⟩⟩⟩⟩,⟨⟨⟨⟨r78,⟨r79,r80⟩⟩,⟨r81,⟨r82,r83⟩⟩⟩,⟨⟨r84,⟨r85,r86⟩⟩,⟨⟨r87,r88⟩,⟨r89,r90⟩⟩⟩⟩,⟨⟨⟨r91,⟨r92,r93⟩⟩,⟨r94,⟨r95,r96⟩⟩⟩,⟨⟨r97,⟨r98,r99⟩⟩,⟨⟨r100,r101⟩,⟨r102,r103⟩⟩⟩⟩⟩⟩⟩
 exact (bk 55 uCqg (bk 79 uCqh (bk 83 uCqi (bk 23 uCqj uCqk)))) (load r)
private def uAWI : RArray Formula := (b 57 (b 28 (b 14 (b 7 (b 3 jVmX (b 5 (b 4 (l (q (a (a jVp jVAK) jVR))) (l (o jVc2 (q (a (a jVf jVAU) jVU))))) (b 6 jVCT (l (q (a (a (a jVV jVAU) jVI) jVB)))))) (b 10 (b 8 (l (o jVCv (q (a (a (a jVs jVAK) jVN) jVD)))) jVzG) (b 12 jVzH jVzI))) (b 21 (b 17 (b 15 jVTN (b 16 (l jVmY) (l (q jVmZ)))) (b 19 (b 18 (l (o (q (a (a jVw jVAm) jVY)) jVma)) (l (q jVmb))) (b 20 (l (o (q (a (a jVy jVAC) jVNG)) jVmc)) (l (o jVDW (q jVJ9)))))) (b 24 (b 22 (l (o (q jVEu) jVDA)) (b 23 (l (o jVDa (q jVJT))) (l (o jVMH jVEZ)))) (b 26 (b 25 jVBv (l (q (a (a (a jVv jVAU) jVI) jVW)))) (b 27 (l (o jVCX (q (a (a (a jV9 jVAK) jVN) jVx)))) jVXM))))) (b 42 (b 35 (b 31 (b 29 jVfO (b 30 (l jVmd) (l jVme))) (b 33 (b 32 (l jVmf) (l (q jVdH))) (b 34 jVaz jVa0))) (b 38 (b 36 jVIt (b 37 jVCU (l (q (a (a jVfT jVDR) jVAS))))) (b 40 (b 39 (l (q (a (a (a jVD jVx) jVC0) jVAB))) jVbg) (b 41 jVbh jVBy)))) (b 49 (b 45 (b 43 (l (q (a jVR jVDw))) (b 44 jVXQ jVEK)) (b 47 (b 46 jVVT jVA9) (b 48 jVBh jVIA))) (b 53 (b 51 (b 50 (l (q (a (a jV0 jVAD) jVj))) (l (q (a (a jV4 jVAH) (v 0))))) (b 52 (l (q jVmg)) (l jVmh))) (b 55 (b 54 (l (o (q (a (a jVAK jVR) jVN)) (q (a (a (a jVAK jVR) jVD) jVAl)))) (l jVmi)) (b 56 (l (q (a (a (a (a jVbj jVB) (v 4)) jVZ) (v 3)))) (l (q (a jVAR jVu))))))))) (b 85 (b 71 (b 64 (b 60 (b 58 (l (q (a jVHD jVCg))) (b 59 (l (o jVFD (q (a jVAW jVd)))) (l (o jVFD (q (a jVLL jVa)))))) (b 62 (b 61 jVBe jVB1) (b 63 (l (q (a jVAB jV1))) (l (q (a jVAS jVt)))))) (b 67 (b 65 (l (q (a (v 0) jV5))) (b 66 (l (q (a jVj jV3))) (l jVmj))) (b 69 (b 68 (l (o jVDW jVzJ)) jVGZ) (b 70 (l (q jVzE)) (l (q jVzF)))))) (b 78 (b 74 (b 72 (l (q (a (a (a (a (a (v 6) jV4) jVAs) jVE) jVB) jVAu))) (b 73 (l (q (a (a (a (a (a jVQ jV0) jVAt) (v 5)) jVD) jVAl))) (l (q (a (a (a (a (a (v 9) jV4) jVi) jVAd) jVB) (v 4)))))) (b 76 (b 75 jVME (l jVRG)) (b 77 jVNF jVK8))) (b 81 (b 79 jVK9 (b 80 jVLA (l (q jVmk)))) (b 83 (b 82 (l jVml) (l jVmm)) (b 84 (l (o (q (a (a jVJc jVAs) jVFv)) (q (a (a jVJc jVA7) jVF3)))) (l (o (q (a (a (a jVAt jVFO) jVe) jVG)) (q (a (a (a jVh jVAQ) jVl) jVAd))))))))) (b 99 (b 92 (b 88 (b 86 (l (q jVdI)) (b 87 (l (q (a (a (a (a (a (a jVc9 jVAO) jVJ) jVAo) jVe) jVAv) jVH))) (l (o (q (a (a jVFq jVJ) jVY)) (q (a (a jVT jVG) (v 4))))))) (b 90 (b 89 jVHz jVEI) (b 91 jVmo (l jVfQ)))) (b 95 (b 93 (l (o (q (a (a (a (a jVFq jVi) jVJ) jVY) jVAm)) (q (a (a (a (a jVT jVh) jVG) (v 4)) jVAQ)))) (b 94 (l (o (q jVM) (q jVFp))) (l (o (q (a jVEg jVZ)) (q (a jVV jVn)))))) (b 97 (b 96 (l (o (q (a jVD1 jVEi)) (q (a jVQP jVD8)))) (l (o (q (a (a (a (a jVEy jVAP) jVn) jVAX) (v 4))) (q (a (a (a (a jVXH jVAL) jVZ) jVAe) jVY))))) (b 98 (l (o (q (a jVHV jVBO)) (q (a (v 3) jVA7)))) (l (o (q (a (a (a jVH8 jVY) jVe) jVAM)) (q (a (a (a jVl (v 4)) (v 1)) jVAd)))))))) (b 106 (b 102 (b 100 (l (o (q (a jVcN jVAX)) (q (a (a jVGc jVK) jVAe)))) (b 101 jVmn (l (o (q (a (a (a (a (a (a (a (a (a (a (a jVIG jVI) jVy) (v 5)) jVB) jV4) jVAS) jVO) jVY) jVq) jVDf) jVVN)) (q (a (a (a (a (a (a (a (a (a (a (a jVp jVN) jVa) jVE) jVD) jV0) jVAB) jVb) (v 4)) jVK) jVDj) (m (-3) jVAO))))))) (b 104 (b 103 (l (o (q (a (a (a (a (a (a jVaR jVK) jVB) jV4) jVJ) jVo) jVP)) (q (a (a (a (a (a (a jVJa jVq) jVD) jV0) jVG) jVM) (v 3))))) (l (o (q (a (a (a (a jV2 jVAg) jVJ) jVo) jVP)) (q (a (a (a jVAi jVG) jVM) (v 3)))))) (b 105 (l (o (q (a (a (a (a (a (a (a (a jVj jVE) jVJ) jVl) jVAO) jVFO) jVo) jVA2) jVK)) (q (a (a (a (a (a (a (a (a jVJw (v 5)) jVG) jVS) jVAW) jVFv) jVM) jVBD) jVq)))) (l (o (q (a (a (a (a (a (a (a jVGA jVN) jVAK) jVAA) jVAq) jVJ) jVAV) jVr)) (q (a (a (a (a (a (a (a jVR jVI) jVAU) jVAG) jVA0) jVG) jVAr) jVc))))))) (b 110 (b 108 (b 107 (l (o (q (a (a (v 3) jVl) jVq)) (q (a (a jVHV jVS) jVK)))) (l (o (q (a (a (a (a (a (a (a (a (a jVRg jVN) jVn) jVk) jV4) jVJ) jVl) jVr) jVo) jVK)) (q (a (a (a (a (a (a (a (a (a jVAU jVI) jVZ) jVL) jV0) jVG) jVS) jVc) jVM) jVq))))) (b 109 (l (o (q (a (a (a (a (a (a (a (a (a (a jVAu jVA8) jVEC) jVAG) jVg) jVP) jVG) jVS) (v 0)) (v 7)) jVEi)) (q (a (a (a (a (a (a (a (a (a (a (a jV2 jVAl) jVAv) jVFk) jVAA) jVT) (v 3)) jVJ) jVl) jVj) jVF) jVD8)))) (l (o (q (a jVN (v 3))) (q (a jVEE jVP)))))) (b 112 (b 111 (l (o (q (a (a (a (a jVf jVAU) (v 3)) jVB) jVZ)) (q (a (a (a (a jVFl jVAK) jVP) jVD) jVn)))) (l (o (q (a (a (a (a (a (a jVU jVWR) jVAK) jVD) jVAq) jVJ) jVr)) (q (a (a (a (a (a (a jVH1 jVWQ) jVAU) jVB) jVA0) jVG) jVc))))) (b 113 (l (o (q (a (a (a (a (a (a (a (a jVIG jVAU) jVB) jVg) jV4) jVh) jVS) jVM) jVr)) (q (a (a (a (a (a (a (a (a jVp jVAK) jVD) jVT) jV0) jVi) jVl) jVo) jVc)))) (l (o (q (a (a (a (a (a (a (a jVIG jVAU) jVB) jV4) jVh) jVS) jVM) jVr)) (q (a (a (a (a (a (a (a jVp jVAK) jVD) jV0) jVi) jVl) jVo) jVc)))))))))))
private def bKC:=tree85 d (fun i=>[Jt,Ju,Jv,Jw,Jx,Jy,Jz,J0,J1,J2,J3,J4,J5,J6,J7,J8,J9,JAA,JAB].getD i Jt) (fun i=>[((fun t=>jU (t%268435456) (t >>> 28))),(uIU),(uSL),(uMA),(uCS),(uC3),(uSD),(uU9),(uDL),(uCi),(uBz),(uDt),(uSZ),(uF1),(uAV),(uDo),(uY7),(uOt),(uCz),(uH2),(uAD),(uAe),(uSn),(uMR),(uFW),(uGX),(uYV),(uBI),(uAt),(uCB),(uBi),(uAz),(uU),(uAZ),(uW),(uP6)].getD i ((fun t=>jU (t%268435456) (t >>> 28)))) ((fun t=>jU (t%268435456) (t >>> 28))) 7 5 6
private theorem uCql {c:Context} (h:known c (follow uAWI.get 87 false)) : False :=
 Gap74.udp (d 23 (d 4 (d 88 Jt (d 90 Ju (jU 4264716 0x3387c1a0fd65078929fd41))) (d 88 Jt (d 89 Jv (d 90 (d 58 (bKC 0x54151415a6ba425e905c1e62826f2c96848c38a40410432eb80bf881495eebe7878600de9c3d27907c15174b1577e9a42227af482e0f3096209bcb25a1230e29010410cbae02fe205647a6ba52f879e16d446e3a38fc3f520d8900f060a126201301ee8fd83c2d4e109be4e87e1ea4c70fc4621c64e7c3d642a1f9f0f3cca70846f9c3e87d49036100b41828898884e07282a2b7469714ca4f24ec9017c1f23187c08949cf0ea41d1bbf1a69c99989abcce0e074205c5cd81c64409cc4051fc3c1408642f1f589e534557a71840c3992211330204d7878a109c4e96dae29ae90fa81c444037c67e318881286bf7f203a1fba2a9a963a66587e99cc3e3e43d71129395c160b992be4cc9007f0f9d608126120a81cd0e20f6767ab108315400b9fd5dfd5041e07911a33) (bKC 0x151858d099c904ba04bfcb2988839fa7e3e7ae38eccfa7d25fa6094f136092ec9f9c93e8c828a04327b8fa7c69d631b33d3d0be9014e0d842f13e709e8c0209858ef3d5b707a6222cd6c8bc7955c2f0426557389d99690a5ae441dfa7e3e793e71c7667d3e92fd304a789b049764fce49f464145021a39c7d3e34e4f318d99e9e85f480a706c21789f384f460104c2e6f8f56dc1e9591166b645e3caae1782132ab9c4eccb4854d77b166a58a8e9320c1895932142b2a824cf332d6d747cac863a87e181042bfe0a145160d81cd08879a8620e116145f35a686c61f8f7e5d7d8ce3371e6079fc000f1f1f43c883309d8e3eaeba93a4630afc9ec51f8f0af48c4a89eba3e2ad9882171fc7ed78c72c36f1e0f81ed3c00172d211e9244bd4534b1085704325f8fd7e7f2bce4bcc1738edd7bcf1e5c000f7f71cff5d725d7e3f9e8ba1056c87ab731efdc8f05b8fcedc7bf800919f878ba010e5f2e3ec885690c12ef5cad7ee0783c26e3f3b71efe00147a9368fcc72fa3c8ad490b15ef8c108e31c368ef1860c030708f4581020a104281401c8ae079a861fde381f08de3f9edc7dfe0825da64c963d14797e8f92910ac3153d3605f35bc0ef8bf93afcafc7fbf8ffc5e3f6ee77ff030180e032396d363cb51936d5e5ff47f9190c4e741931313f8588f07afcd6578bd2e797079af1eaf7cb8006705efcf975f465d104f3e1ba5ce0a03a0582309c030080a358730010044c35094440545304c5a20c1048173103f47a70f1f13b47b87e31abe10844a31595494f23125253e47952269d0986e8763f6ef1f758db9e9efe0023ed653693c2eba13f9108f8b11eba189fef9ae0075e1f8fe27aedefaf1e3dd93bfe0810704eb9b27e58fb44eddbff24889a7c4e987a77623f2f2f55450dda6fd0004d39575dd21026c336131bc7c7f3c71cb4c33fe3ec001753676c84175c4d742733ad1f9c0781e099cf1dbc7bfc00053494455875d1f115d40b0be47f11618498e143845e8f7c60c104021438b8d810184084c2e038d3257)) (uU 0x814910481231048063))))) (bKC 0x110d78545054aaa91a742955229e90126796490e236bcfc84e8254d04e1784625ab04e1edd44c109a3e8cbe848c4c424257009a8e0b45d894e0aa469d0a554c92024cf954a434423222120204a52422106a1e0f)) h (by decide +kernel)
private def bKD:=tree85 d (fun i=>[JAA,Jt,JAC,J2,JAD,JAE,JAF,Jy,Ju,JAG,JAH,JAI,JAJ,Jv,J8,J5,J6,JAK,JAM,JAN,JAO,JAB,JAP].getD i JAA) (fun i=>[((fun t=>jU (t%268435456) (t >>> 28))),(uG0),(uBj),(uFS),(uGu),(uF),(uBi),(uEO),(uYe),(uEA),(uIe),(uDt),(uA8),(uBb),(uFX),(uHk),(uBh),(uAe),(uTG),(uIr),(uZw),(ua0),(uIt),(uaF),(uAG),(uBq),(uDs),(uSs),(uOU),(uV5),(uKv),(uFG),(uG2),(uYh),(uGn),(uF7),(uAu),(uE1),(uCj),(uGm),(uB3),(uS2),(uFf),(uHr),(uE3),(uSW),(uCA),(uVA),(uE9),(uBT),(uA4),(uaM),(uF4),(uGq),(uUr),(uEM),(uCC),(uJp),(uI),(uQv),(uYT),(uCW),(uDA),(uWF)].getD i ((fun t=>jU (t%268435456) (t >>> 28)))) ((fun t=>jU (t%268435456) (t >>> 28))) 7 5 6
private theorem uCqm {c:Context} (h:known c (follow (follow uAWI.get 87 true) 76 false)) : False :=
 Gap74.udp (d 97 JAA (d 74 (d 96 (bKD 0x74b0ba9a22e06d778c499223cb87263d8915e4c999020d1eb793fc78cd90c47ee0dd5d3648f289eb8e99e9c97e98258f20868db727f0fc3cda190dc886ef74d923ca27aeb868ca2fd863a31bdc9fc3f0f1b42b178d96ba30919110f17170359492b030740be93e1e18d8838c10a06607229aa8e5c9903e2408a39a0d9ca26dc26144514d3046c92970fc90c44ea8e5c9903e2408a0db41b3944db84c288a29a608d9252e1f921909c4859abab0302d4f110c2072c3247278b924980024755f1c6590a43ee05d4f9c499223cb87263c9e579326700835a4d5f4aa1121785cbe2e5ca0faa9e19e0b8cb25de1fa23aa83c000a8c1864c4c3003dd0bacfc4c911e5cb832f93fc061d490bd7d220cc548520f1f171c83ea607607244761f88ea849f1050931309c0e19) (d 20 (bKD 0x74c62abac8762e2652103c30fdb7eb8f31f81f6ec58107f263d8a02bb083c41f4a06a16a3d29fb6fd71e63f03edd8b020fe4c7a25404761078ad281a85a871e187f9fdc33c07ad9d10c20534741e46a05155d1043083f48890c0fe947f9fdc33c07ad9d10c20534741e48a04155d104315d22242f3bad324442c1c90221008c4c5f140d017379dc8ba22584af58030222c738120e3c1040820f07c0eec4ca421fe7f783361c9a3f8b32ac88f142c0894bb33b121842a33950f5a0c0ff3f59619e03d6ee1842a38263c8b40aee08610ae3c8585f4a86d1fe7eb2c33c07addc30854704c791e811dc10c6f1e42a2ba13a64891615008c804884c8c0ccc49cb884a0acc8bc842627bec06308803087e2790253887f083647236175905488d0a39) (bKD 0x2a3b6190ec4d7974a4786269fe8f8e7c9830e1c780f8e2c47c8be2200332a0588b4393044415c3583bfd1f1cf93061c07cf01f1c588f917c440066540b116872608882b86d079a961fde0cd9b03e3870e0bc7162bcb606701db8f3bf109f0b0cffde0cd9b03e38703e178e2c5796c0ce03b71e77e213e1619c38d3aa7ee67939f399d11e21e91e21e7e63287b5b6490804dbea903a6b91cb68b5d309b649e1208f0c06b86424c46805b03aea5fb8fe7cff9fae823de823c14d7123deb6725056deae026492429afbc4405739e5453d616f84948d00a807e2384bf7708ce338c6f2bc2f3bc7362041005473000f14cd703c4f11ddc83048147c17611dfe7e82c71e2d83d8080122c7031e0c2041a1081decd4b0f170c5d7edbf5f18fc0fb0dd3e171bc2d6f25c4174e8ea933a9f55696e83c42b4874f7fd7e18f63d8eb8e99e5805c227fa66d9ecc1e4808a64ab0b86f7447e6e3f2e478238f11c23df0139e5c38f467c8e140df811df443d7f301e10ae0215643a12425342701dfcb8f81e3c3ec605c17301e1782ee4bd1aa1bc0bb0c8b93ce87014a2b1741c44a704303d9165e0c070fdd3f0c7b0cb3bab8f9bdcee7f2608047f5c3549f34f6fc2e81e5127cf1ec828c91008a07a62bd9c4e93e53c4ca6130a9a59685c12d2c66cc588443f994852921b9a7d74b24321110ea11129de57b389d93c4ca6130a9a59685c12d2c52cc588443f775214a486eef3648642221d42222b9e9afde7efabcb562c58f7065c5832663ae5c99221fe9c593b56be7706487922576418848784703dfbc9d796ac58b0f7065c583266cb97132441fe9c47276a6e1ba41e488aec87adf7ae5a8fe6798fc6b1bab8f9bc7bbc61027f4db6dadf7ba0f5f85ac71e18ba7edbf5f18fc0fb0dd3e371bc2d6f1882e9c24ea933a9f566dd07885690e5ae4fd7f898f9a3858faf8fa79f9b9b2241b1823cd36d3f2367f2803485128561eb3ee88fcdc7e5c8f0471e23847be0273cb8f1e8cf91c281bf023be887afe603c215c042ac8742484a684e03bf971f03c787d8c0b82e605c2f05dc97a3543781761917279d0e0294562e838894e086071fccf31f8d6375737378f778c204fe9b6db5bef741ebf0b58e3c30685cbf98c2c7ac2c1c8c2fcbf2f972742e2512e531f6098ce0bfa9363035437ec4394522b04612252fe98df8e9dbcdad8d8d8f5f3657cd998b9a77e6cc943ce8615ea9ba957cdbd87540694aa54ac1ca48784f039bf1d3b79b5b1b1b1ebe6caf9b33173b3f3664a1e74318f54dd4abf7eea80d2954a9588ab7fa5a3383838f383939fafaf87ab0a58f5a4817e285745c286aa345c45cfabd584a5a1d5176722c1395f745fcff45c6780bac32cb055c2190c50042e08af8790c2404f0b219a9cd05fae7e58fb2e4c1389e9389e13b253e32466dc79606751932e8cb983366011a357e4444f9bf5d3e0dcf1bae44e13c57a4f15e17d13aaf8d941bf047745923a766d5973066e00a850ac8e898973f346c30c7b0cb27e3f1f3ab040a3da613d4dd35dbf606abf0c46f74658910a51))) (d 59 (bKD 0xc6b0bebac8324608f6fd101d0833d0e4ef8204d85034070b4c7d7cf196186c98279db3fc32a47fbc20fc5f22ebf3ec04004a78057a469fc41687cfa4c42010d891604089123da0ae46768f830cd88052072211) (d 100 JAD (d 88 Jt (d 19 (bKD 0x635d3a113f3ec06090be410ee12fc7f0831b7083fcfe8f19e03d66984f1e73d724469870454be67c8690b35e5c3c303fcfee19e03d6cea840a68e408f235028aae986107e9112179dd2bfcfee19e03d6cea840a68e408f245020aae9862ba44485ba75a547863fd9fe603f4c9a7366d07e40c0a7ed7c2e5a07e783a417355c31cf97436667680439b787fb1fb81fae7c593066c28e4702445d102783eca757c60010207e487c87d5f131f071debb9d359983bd307535693646223331e674c9f1b55d8788090908f8d14d10f2e80225424241a15b48021209180ce3cb8c741f1491c5c725f54b0020819c1046c382403abcb7e8fd676766becbd2b97fa454ade55d47e8f31e6d1d5fdd0395153387787b2b47fac7e8e1300fe4623278dd03f88064147362143f901d3c24808483603961755b29aa81ea6183eb3f7c9e32c30d9304f38a810792198108621f3d20c215e10c6fffb3ef98c6b18d99ee6c40fc7e4f567e60f10af213ddc61f59fbe4f189e30c364c13ce2a041e48660421887cf48308578433b7fecfbe63193cc63667b9b103f1f93d59f983c42bc852c7a67e99fbf0c0b8e5c38762604f9ec489b3e987239fce4cb7e10c24e3f4cfdf8605c713e3870ec4c09f3d891367d30e473f9c996fc219d9ee9d08a8da4996341e183fe7f42eb87163c07c0bae3c7a732848b151f23a29f113d429922648ab9290f6beff9fd17af0713170f0b2b1b1b4b35330121655f1a05351b650535213121572522055dff3fa175c38b1e03e05d71e3d39942458a8f92514e889ea14c9132de4a43ba7bedf28349606211181c0a48650ca1c43713872323c4de273783ce2c20903ca28347887478a55d08a98e187c0014019838f0b275748c0c22a3c2003a6fb1c421204c3284e239fd673fcef478413f9a36ead24cb7b3e54470c750fc3020917828518603a078a3c31fd1e33c904f34ae14c817600ba02878128a2b8b2144de9be3a3060c58306c3c7302078f26a3f0182158414408502c039fcc30c90c92cb0cf1d8207e3e6bf0c20af88492f6fe13c07c0dd8dd09c73e6cccfb080e3f1bf3e3e7f0819a900c40ed47863faec0b8e7c3890a64c1f6244ffa61484cfcf3e89922af842f938fd60c18f06140af3020f9351f27903042b08288109856073faec0b8e7c3890a64c1f6244ffa61c8e7e79f44cb7e10b63e5b) (bKD 0xba52503d8d0d985c31929ee1f3029a66cf9b366408640e0c6d423900b968278e401e20d9cae1cfff2b3822a220d02bedbf200ae90681f97c3e7f12afac6a4c278085c6f442113c4eef1003c442fbec5e9eabc7f5d9dbc1fd83fb462f13b614247d375cc730fdc1ea4f8fc1e873efa86ce94626051b368de4b4207ed0eb26cb09f097cfa97f7f17f85fe75817d2cd6ae57170e288540a4478fbfad3ebc311a894ce1d77e0925a1d008eba121ece84a0297c02152213102195c4538184d4b850075a309fedffcf027e9e4b01984f7335a13f231e07146816088772f413f3c67c20e678ae14534302481cbabcb7e8fd676766becbd2b969a43414adf23f4798f368ead2c8e8a99c38e7adb34c3e3a3060c58306c3c4f60d9469f827e0a2451e1301c7e4f18d234ad630fc8f3615e46b13c1ee39bf84f01f0376374271cf9b333ec3c393f35f1f3f840cd48060073f98619e48239619e23f06719f809f07b7e21))))))) h (by decide +kernel)
private def bKE:=tree85 d (fun i=>[JAD,Jt,J2,JAE,JAC,JAF,JAG,JAA,Jy,JAQ,Jw,JAI,J5,Jv,JAR,JAS,J6,JAT,JAU,JAV,JAW,JAB,Ju,JAX,JAN,JAL,JAY,J9,JAO,JAJ,JAZ,JAa,J7,JAb,JAc,JAd,JAe].getD i JAD) (fun i=>[(uEP),(uGq),((fun t=>jU (t%268435456) (t >>> 28))),(uSy),(uHp),(s 4 10 18),(uAC),(uCc),(uU),(uDt),(uZc),(uTM),(uK),(uGE),(uPs),(uD1),(uBi),(uXK),(uMa),(uIb),(s 5 7 13),(uWY),(uGw),(uFX),(uDv),(uVC),(uMg),(uHu),(uAe),(uBs),(uIv),(uEi),(uYT),(uIy),(uQh),(uMX),(uS3),(uHy),(uAz),(uAD),(uON),(uCH),(uA3),(uGp),(uE9),(s 5 14 18),(uIu),(uEU),(uBp),(uDO),(uMJ),(uR),(uAA),(uHW),(uVe),(uBg),(uDX),(uHn),(uU2),(uFS),(uHi),(uOw),(uNB),(uFe),(uW0),(uJn),(uIi),(uOB),(uQl),(uZx),(uOS),(uUh),(uIk),(uIX),(uJb),(uCK),(s 5 7 16),(uKr),(uMc),(uHk),(uQP),(uSx),(uWF),(uA9),(uCR),(uTV),(uP5),(uEM),(uAu),(uDN),(uCj),(uG2),(uS2),(uK4),(uES),(uIg),(uF8),(uKA),(uDg),(uJX),(uCW),(uCB),(uBI),(uP6),(uDq),(uQG),(uAj),(uD5),(uBW),(uMR),(uCr),(uOJ),(uGo),(uHO),(uWl),(uGQ),(uDZ),(uAZ),(uEe),(uEY),(uJx),(uOo),(uJz),(uA5),(uD3),(uXO),(uNE),(uFD),(uOg),(uAV),(uKl),(uPo),(uEl),(uJ6),(s 4 12 28),(uFg),(uAv),(uUt),(uG5),(uRP),(uF3),(uE0),(uE3),(uZ3),(uCS),(uD0),(uIm),(uGR),(uIR),(uOU),(uN4),(uV6),(uSH),(s 4 11 27),(uSM),(uVY),(uAd),(uHw),(uNz),(uMI),(uF),(uAL),(uMp),(uQu),(uC1),(uC5),(uE2),(uCJ),(uGN),(uCI),(uAS),(uLB),(uAt),(uFx),(uTC),(uHM),(uIE),(uLX),(uaO),(uBA),(uDR),(uNr)].getD i (uEP)) (uEP) 7 6 8
private theorem uCqn {c:Context} (h:known c (follow (follow uAWI.get 87 true) 76 true)) : False :=
 Gap74.udp (d 58 (bKE 0x191741b60120a0207) (d 88 Jt (d 108 (d 17 (bKE 0xc8ba7626147e3cde19717387f02f71f447491fa0aa411946604187651c650d0139a0f170c13fafd5747c0bb1704e310f7e2668c522088bc2d2461309213904b38e295cbc8388d0e88c05c64627f5faae8f81762e09c621efc578a44111719969230984909c8249c714ae5e43e03e325c9fd7eaba3e05d8b8271887bf133462910445e1692f09a213904b38e6f2f21e01f13fafd5747c0bb1704e310f7e2bc522088b8ccb49784d109c8249c7379790711a1b10c0b8f0c3fcfe8f19e03d68fc0207f9023c892805f4150c20ae3485a03c67fcfed066c381128f20080fda71ec18006060dfc42800e2a220219) (d 99 (d 89 (jU 4229773 0x7a67490f20c0b9cfb39da3) (s 4 10 18 0x22209180e12ccb22e04345cb620c83044162053e2fc11)) (d 97 JAA (d 21 (d 105 (bKE 0x14436d1766460cd51a3b5aaeb66417d49c9fe1519676aea49cd40cf311ab95d67b27f36a6f0801fc613cecb781185945410f1c1022981a0ef75ed686ee5e08999919bd4ddd18fd5205d206048b849554d1e1806fdc941e393afa8fed0f9f1582f74b25a04f7728ee48fe58603065fc90f821f087221f09fa47eac7058275e9d7e0a2819c1680ba4b5dcee58a816a94d4c2f764ea44a50f0f3d6035204716efa8f90002f8490d0c08205c79aa685fc74afbebf630b78678c3d3c3d1cbc3ddfb6308084705f7e9dd339b9b91a775feb8ca1212fe5fec20a46845702fafb9fef9f1fcdc9855e3467d7af0ea0746fd98e1cbc19e8df30de7e437437d87f71bee679726be6bf612423402c81708aa4d6b42418403033cd7c5e8e7fb5fcb0f92cd61f2f87cae3f0d8bcd64b04020cec74789c4e334fabd56282413c9e3f23889e17c7e9afbdfa7cb05e6993f1f8f9d5779b630c3f9e4d933eb2d9f2ece594fa7afee4410affbe3dbf83ce796df9c7584120f1a223e2efae380202be1684f8221d1657242c1008204823c796c675c5b0a301c0fe0d1d2cdca141650911041406e4a421f) (bKE 0x512968305d9d9118a391728012346ce6638499e1d655ca91e12907c81e5fa3faa7c771333234f374b3c3a30a0a3479b456511be1fdb531a2159a570f097a232a435968e3259b2682afa43dd4c28535bb72bb158d3f85e49c04787f5dfd7b3b27033f35efd4ec0001ac53d73526f1fdae94ac4094515c3823e3fd77faf73b934127f35f7ea3b80402d5153b535137c7fb5e94571092854ae1f117c8babf9fd0bbcf01728287cb1fa48821e42d089ff400278790711a950d00b8f436a15faaf04fceb0992cd66f33919c3cfd60c06223c17d17cddae3715a7d7d62c263388443cb945f1d68c4c0a366d1bca708f143ac9b54e3c2420e5a4affb1fc71301fd191a79b91c87461414a7450fd7cc68fe12435221a017018412362b05014044532ba22e45681c0c42268246cbe210b47fdb645f147ea64d867ec387b8b4e3e447a9c6d40a72070e2020510dcff08683de68d23cedbacff60904ea49a40ce32390338c8cc4cf99a92cd118a454ca150892e5f4a3c451de5c3d79b5ad0da8307e77e9f5fc783f63f678fcf62117c9a47a691eeaf2f990b656190e7340e1f87f778df9f02eb3d5f01ecfbc00117ef3eb63e0fd3eb10833e0fbf0e05f9f0bfb5e2e9f2fa4ce6735798278fb4c080446f1f6ff8cc46bf2facc48444f9f88037c5fb5e13ebf8d813ab3b57271e1ed608088e1e9e2e7e1e667fe1e3e27eec50919c411ae4c0b18d7226438f1e78859ae59541305d16ba3e138cf25181fb7f1d81f4cd81f47d1f1d19a74c3065684f132bcb5762fdb1c46ce570e863f06a6e04350c3ac729e4acb5a6dbdeb1f59ad3e24da67bb6ac28144c35460a4d2eca952974d2bb4652f3d5e969af5951287f0e984189108c805c7e8782e13c4fbf3cf5f1f12c0008f9d76cf116f2cff1083f7f03317e3f5c0b84f13ef66cd81f47d1f1d1c930c191ab43e59b1a6c99fb1c58fdfae21f0b7e22726f8ec5be1b58bef3c2323ccf5f2c3b37fa3c08020d71ed3714c931dccf5dcb71ed4f12088478c23214c57971aebb7a1926afa19a4800261a3ca783cbf3ea88423e190208d0d86c05d02343935e4464ca512f44981714ebec9cf7279b9dc3f6b47d62115c69e3d723634b8799446b8bc1909f18279dfcf7f6c5de0fee3f8ebae18f177f8820f278a211b4792cc7cfe628ac4d0f84b8abc1d1c279f11ed91fa24e213c24e78938ba5d2e0f1e45ef893950a8794fcba3d78ecef1e24ed4aa562ae8ac23cc47eb2fdbe583f34c9f8fc7ce8d3cc6187b45118de39dbf3d9cfc3310e5a0252424b)) (bKE 0x2e2821c8ba14fe3f61db07370b273f247101d2765016c1c20101457710377fc10d8b38c0f0fe0b39e7af8f19e58002e7e8e608af90f58843385057dfa63dc7e90af1e243ac002eaf08cd20fc8fc242ae3cd5e8e7f77e1f9b0f2b3b3f73f0376aeac0808ac7c2d3ed4d0be9ba2f562444ce1f14f5f932f6c3ed1872f2f1c3ed582049d393ba1baf5649115990c0a3bfa63ef1fd11578f9483d70412f4f92c877481d725001785c4fc06ca1339209740926e6a13))))) (d 91 Jw (d 103 (bKE 0x5f5d176122c1efc42a109e81c69e7d360110988480ad5c1233e22793d65f4711d089842208a38f975c210197411e6ad4c2181c67a3af3d9ec9a3f681270e8d9893045a3d1514570a8c7c364110c6dd7691abd3a748e44b8367f41025e4c5b3162d0f45123386261cf404718f57e3f3f8f629e1a3fb81089cbf82742f89e71277cdf0a19c3424e3a73a8304f39eae9e7f75b97e65347f680423f84f93698a5848fd1e8288a0ae0e535281f01786c2c82238dbd7748eaf6767647312f47b0c0c5f27171378e2e2e87b1c2c2b9b90e4bf9e808e89e73d5d3cfeeb72fcc57c4d1fda0105717f09f0e971389c1e3f47a090575887c5dce6204601ea07821608b4409104380c4a0128ca011f0da400f983e10f8a15112bc3f2de25) (d 111 (bKE 0xc6c8ba3d1fbc7cba67d31e3af1b8f165e0462448bf5132d05092950c00bc3a1c2e3d0354142408246bc077d5d0e7f2bc411ca7b475f592cdff1e9145cce17126dfefadf9be41ca6a503d02e07) (d 94 J5 (d 100 JAD (d 98 (d 22 (d 21 (bKE 0x298a0d0b82089f99f5d41c93870706fbfc28dc9cd8e90518447c51b434a874dd9d89843948eedde4a003ee1361f1f242262a8dc54b9e675212a3f76b4d0187cc3e5d673e8e3e692c98d8435611748aac8466453e0153582040624701048b2c89a511d1b935d5fcfe83de780b8cee2847583c8884d23a090623c448548be931691ae6cb8306675cf60d5435c27c1466a3c2602f7c3c30676f8c781f7cf809c316cecd8a24bc59210f91282287a39024cd1a24ae212103343822017e7df3ca1f04ef930e02f017ee4f8b26a138443e44a2891e45685226cd93571290819a1d11c0bb3b7c63c0fbe7c04e18b6766c5125e2c9087c8c4114311c812668d3788487689c6078af3f4d79f695961c37557f84eb9222e9db445cc0d2453c7a35273c8792257c43f43eaf3f4d79f695961c37557f84eb9222e9db445cf0d2450c7a35273c87937e21ea171e7977fbd19a3f0ca3eee347f945074799a68c991a67c99b2308ed1f00d42e0a6f57910d078e3c4baf1bead18691b81947f5868b03bcf10ea6a9245d1c96b4f491323ea4ac8f847e1de7d2155881c9350a2b645e2368c281d66fa3fc719a3ce03c4ae27d02988c4248d0309803a3c2a1a41826a5c3402fe9f3edf7dbc4799c4715cafadd3b9fa91d313e7cd93aaa2bda0ee35715cff3afc52aa229ff557626f93bf31bf32f693c0f748dc0f7043c32f6f3afbcdf1b9982e2b3b85d2ecd7c5c83f871e7c9f12cfb8c4c8a036811c8226480227bc78f93bf31bf32f693c0f748dc0f7043c32fde37f78bc7f1b88f7171b890f770ba5d9af8b907f0e3cf8fc5e571ee428a68786102e3e67cdb4c6498c306f7ec10a8e08a38c282833e138c8637c2189e7f9bf3ed7192e30c1f6fdb23a48a38c2828b46139e7e10b0ef90945d3b137e6df97e1a618e76c6c15f2132d3f908ec830c94805205c786145352514883860c9faf70cb0c3777b0f5c9079513095fc1e02d0115c2a3ae3c397ab86f8bcd9585839dd79fd800003979af3f747a71e7620408ea621c1cf17267a7fbd3dc3e375b8dc3ebcb47bbfb8381c3e72b937e2cd969a6e6f9fb9500a4505af120e3ad3716ea22ecefd52683b5f5ef167d180f8446fc90a7ba10130c2c0c04b023af8ac6a44a8b280d9e47c2b36e4241) (d 7 (bKE 0xec1174444fdfea761381320239643ccc39ac84908711bbcece1d0920c134321b017127e3dba36cc798378d1a17644e98ff324c99558094862c815c861e6cfd610f4ff8f110c0eeaf5e0e3e0e1606862277e04043e5e9a028ff0a150a5038d14a86a05da85b9e76ba21f0548c46c1380007b84e565f2108bdd01f1104cf7c3456e75f6ef0ffb731f31f5346f437c727308082f02b9f2f1ef3e72723234ef071f328482623932f2626aaf2891d0dee11c1144708da8c491690875fa7227a3f0a55394a7bb1f77a9de5311dd21d45252a9c12ac824427265204eaa72e3675c7b452988025ed0bb42e8b3738fcce8cdcdc0fd391d5448fa36263e856708444de4e050fa4724382ffa91ee9dc55b6e3dc5a7468bd02353244f934260409114e4e037b067439321e29fcabe266ac7b816e380554ce8a8e9cc1a4450233a288ef10890ad478f0c3241518bb81370e00854674305a212785a064895118ce860a3448fe108487689cf92cf64d0db71fb80fede6d3680bb4d472af083fb68fc562b3d905f7f072bd5f82d3a89c02487187f416d74428a68845f02f920a8c5dc09b870042a33a182d1093c2d0324628896743051a57842121ca97ba26be77d07bcf0175b3c29889ec1e44522b3c288ee90890ad478f0c6cd3ed1e0b9fc7f02fba323d963ca269679e4c4688666b3618648f289fa852840c90e88a05db35f71ec7e3f03f68d2e8f1042dce7262688c95be120f107c2e1943650e6cd3ed1e0b9fc7f02fba323d963ca269679e4c468a665b3618648f2aea14a1032438220171e2218487efc37ecf01e6011f22eff0411c47d1f3d313c4cc5253216130d13f8a551a38b88bd8f072c8e8865fe04085889da4d1d8a4f1398512417426298789dc8a92a1821cb8f0f0044b210885f0d845cf0691a024953258a808c1c608603c02eeedf7d6c4d0404243cbc80ec4cfcc5444020c3042215017a6383e58fd37c8870a49af904c83e8cd3d5112894574c84bb20c137dd20cd0a1a34089625509922158d1103899de821c8fe5288ef24e0c85c94473910c197286190d87a68370c0606730552ee018b80444beaab37c7e1e3f80c1212e1fe34fe20a136160e817b4ba133af38d0f7380f52394768d849128220aaf027c490609a950c40bc4d278f46387e2591888c07e3794bc208cc582b84e95c78ceea62381297f5c23cb2cb2456d7dfdf5442549e3b) (bKE 0x1410cb4d2641c7103040c0cfa04394d0c660a283cc5eeb3afb53d8f9f0f1f0943d958880028398a9ba868e041c68a4c3102e3c31693deb8eeaa9bc73c494a3c11a6b26cc1116a32c49ec9d229177e1a9e776da70103b05398b2c8110802004161302104a1522081215004e2012026201228410fd87930e7f7f38b366cbfd808007d42fcfa060815d884ac1ce7f7f38b366cbfd8103e6d9e7d03040aec4235fe3b7f0df99b0e4d1d917cc4000e47ef5e9d9d79e8082756217ac7749fb979df7a79fe7c7f92789d7750203a5f9d2fa6e3c991270d3bbb707cbdf0fd7bdd3b1333f7fd4fb3c09d642743678d8e610e9211aabf887817f1cc84864bbc78639fbfe8fccd817a642f44e78207c58b162008c928a41df88b80608251a65243d5ce38fdff47e66c0bd3217a269e081f162c591191f0d1fc780304118b32721d2df53fdfbde66c13a644ef4f040e8b16248f9461a85fa3c0183f62cd190dc6398fdfe8f9340ba485d129eb629a444930a3f1cce8a64c85ab5dd8789af992fd9f6783f591fa9d37c337ac59c7abbf427c2859e307bbdf6dc7b8f4e9cbda376c510ff2e6cb112a6d08004cfc978401122661d1ffbe325fb3e66c1fa647ea79e0b1b76dca34de7f577eb052c595db90d563aba1dd292b1340001d2d62113d307830c10704805c9cc9fcf67817590ba3d1fdb1ba4d5e10ae8edc2657e25))) (bKE 0x1845cab645450424574e2303cdad23cd5801cfde382f69c0f05c1364c0f44efa37e4c002e59a5a644ef8f44c84267e1ca7f7cf0e03ccf13c31e0c5af3e0003356ec20826705102140b40bfcf9e78798c7e3f5e7bf8008b949b4da35fac885ac99685acdff3c783dc7e3f5e3dfc004ad64c39fd78fb221584286aed374ec4c3fcfe8f19e03d65fc440ff8e970847e21034f083f9fb82686200de004594c4014ce0046f00359e14210ada38f5a0c7f9fa1ec3b0e07985dc622c43898f22d06ee1188ae3c8304d0b86605d9566d1fe7e87b0ec381e6177188b10e263c8f413b8466f1e418268583202eb22ac2ed4c4c3e968f75334998ccdb4f3611a820d84406d989e13b3f1e183ee8ef4f34798d9aee6c4174e121ca828f5f307885790b19b8fa5c7ba99a4cc6cdb73620ba7090e4c22037983c42bc85acdc7dd1de9e68f31b35dcd882e9c2439d041ebe60f1be42b65e4d75fe7f783260c39dd884057e8c5a5c07108f62123075dba181e51491e4ddf6efd73707e1f07c37ef37acba57c484dd3381eb33f71fa009cdd0d993aed31f4b47ba99a4cc666db8de46a4873a0880dfbc84cc7ee9144df22200ff634ed7abc1026a2c1a02e6a3a45)) (d 21 (d 74 (d 20 Jy (d 15 (bKE 0x3b043e934d5d0be747fb86780be7db1113f083c88e5dc77484484edfc5d2f4b3ea2e2f3bc0b357d2be15f45796fc8ec58bc0f1ae445a28c68da0e84aafabe4b379fc4b6eff3eafafabac3e3df04b9e9fc9fc9f9f97d18e7c1e0f7d0aad04cb64ca4c949157cfe8e3fc7e259c79aba1f9d1fd1e33c07bcb0c911fb10864314011645a0477c431bc590cdb7febf0c7b4cf5c74cf2cd844db1ca04d925df24045f854d9fe7d5f5f57587c7be0973d3f93f93f3f2fa31c9c3c1efa142df132d93293252455f3fb689578fc4d6bf74f2ea11) (bKE 0xb0b956cb088a166bd919d590f8879e387a56cc5e47141b12093c1c7d1c2a83e5cc18fd62082382349240185255972423fc4f43391e15c1781352e9a0822da34ea7d37cca57742539410eed0b4ad0b4d4f9fea5358991589624bb591643ca6758961119ffcd8c5d97c3e10f0b1380b1291173f0f8a6c4711b6369cbe3c3b3e66368a83687ca1ff4cbec77d7f8ff1137f8f4fe3d7d6fbc2aabe795f3d7cf3eded4bf3d5435bd7e5f44381f2db4ec4cf71f9fb7c86be19860b76bf1785e2bf1793e0c7d77202565d87e6006e33a6e3b936de03bd6825c07181ee1fdf6fbafc7e16e7adc2b85f56e15e1f8bf6eee882538ee1fdd1b527c936a6f86fb83c41f2b88f08112201600b8f70fefb7dd7e3f0b73d7e15c33abf0af0fc63b77744127c770fee8de93ec9bd37c37dc1e20f95cc784089100b005c47c23cfdfede21880cf220b1c62188b1c6251831f6bc8899923c23e7836a783e13ce7cd0487fe4430938f9f4befebff1ff81ae7cd754b88fc9af0ff6abcff890483cb3d4a1262416d20aa2dbd798f26b9ff99148ac49a2e3f718fc3e7c97d7ebdf8f7e358f4d74a5c23f135efe555e77e120483d9fe2df8c7cfa6fe8f5ebeefc4d73df9488514fa9cc7d189f7f1fa5cf97fcfc06aefe5de11e2fe87e73e9feae2e2494c7cc72c7365fc0bfb24814c388af9c8af86f9c9fcff0cf017aa81b07acee22447287cfe2241c46a442f02e870de10a8b4721642209a61560981319306e2d47e435ed1326a0258488937b784c6431e100353027017e3f4b9f2ff9f80d5dfcbbc5fc5fd0fce7d3fd5c5c49298f98e58e6cbf817f64902987115f38c3b681f8f6fdfd58e3f1ff823cf7be7be7bc3ddfc863b3fd0e8d860ff8f36cf365f7b57d9f7d7e92d69eb58a2d7c39d91ef23253ebdfb755bd9ee8f747bc7b92e0b80ff51fa4ed4675775719661d4ff0cdc9715c8f7d844517be4db425fa9fa6fc92efb3f25d92e10fce4be79ca42b02c1d994f1207452f8e892e497cfd8a46b15a2b1767e293df258e33f78f67f8fe38f3f8fe3f07de8c91705cf638ae2f297229237909ee48748f1785d365cad07192201500ba4cb53ad6558e191ec8847b3e67ccf332c9b1cb09267da3e4eb03337997daab3cfa9330493927989cf5c4fe6fd96add8963e5843cf4be4be4bc96659966e592c0b0f4fe4be4be75a56af79c97d72c9692cac5079f2cedb4d574fb3fbc7871e8fa7088443f400160c2451a1101726349a1fd17f5dced08ec8e0fe08e9a2d368a4946fe481180cd4e8b692b7e5f2cb0c3e7273f0418c86aef1149e3e0077daeaf391e73c30cb1cf5f060832d423d1fbf33d07146783df86479fc9fe6cdc2cec6dbdd88581804e6c04e9ca8bcad5cfecc9e1c48d898c46046fc3f77fde3f42fd7e67f9f8e319c607fa8c8ef919f881000003fcfe0a7afc911bfa3e1f441804015c87226bb78183852822848790232022222c069d7930a78ce9dca5f27cbeccd983be898671ce79c5981f1f685c4609903259c1baf423e59d4e30cc919338a0e9c53cce27dd4be9f2f661ecc3bf1319ce70fce5983e7d89972311959c370fce6d23eb3a99903119464cc24e4a705902e4c53c7c7cff5e394c3d31fa4c7e5f0fafc4e71b10a8140f63efd1937edf0ff440f51285653a24b97a78f8f9febc72987a63f498fcbe1f5f97889e0f63efc1ee9174ea76f87faf0653c9e2b3dd125c78e5cde8d0524105012800e326e50a17d17df09d7850e1ddb689853c674ee52f93e5f666cc1df44cb3ae703e3ed0b88c66ebd0a9afc627c24e6a4c4102e53c19f0ef52f9f97c67633877d4c8cfa678fb5c585e31bd9ee4ab4cfdff8225e2f15cf722439f2629e3e3e7faf1ca61e98fd263f2f8fd7e2738d88540a07b1f7e8c9bf6f87fa207a8942b29d125cba9e3e3e7faf1ca61e98fd263f2f8fd7e2738d884f0a07b1f7e1325fdfb7c3fd103d44a1594e896e3c72e6f468292082821400719372850be8bef84ebc2870eaa53))) (d 77 (bKE 0x282c2e55c2b22285ba081f968fdf1a0cd8767661598400d38e10805a78026d9c1710be3bc8c69a8edd3b130fce8fe6186780f67c74c433858eaf11f8844b3c7862247e747f30c33c07b3ed8840ff41e7578610571e4278de3f3a3f88619e03f3ed8841fe83c8fc3b86378f213c67791e22961857cfd2b489fab3ac077ba46900ca91a42b1206feb06018325ea922073f16f1fe053bac582c4585713e2f9a1287e8bf5d9d4236460fc11a61636142517e6460404d4d16a41be5e58c21e6de7c88c890abb889915f6a19ab00203bdad5cc8e670855f00021191cea6f9d22219c1d502889e767c9793ef1fc71fcf6ecff10403e8b9d34d0bc2ebb3fc7f27cc50997be1dc4728c474d5ecf8da4e23e229c691a38900434dae880809453cc3f8a68cdda8e242827d4c30f1261ff002c2281381ce21621619604e01651609004239600280284e0b205211c1482b26961e2216082902d1608a90dca3c47d357ecfe36e4e38f8e29f1b91e1175173d176390610f4dafa385415253e363f9a9e94fddba38e55254cc5985e4ae7f7f38b366cbfc7ec0003eef2f188205762122ffc41131b4c231040844855139c4ae566129c83109a138a627680204380ac04135e2a3c2a947f008784833fbabefad89a1010f97a8058b9f993c1c608382402e4231) (d 12 (bKE 0xb07b08b956cae9d8987ee4df9e3c16631f81f9e72131fe9c1a7103c2015e42b9ce7e364bf3f28c63b3b2d10283d93d303640e4301578615cdffb137c78e4443e0767239f8e7ca86202b1d08e6b9142c69a8e972ad9043e917f7c8dfcf1e3c3fc78db8799f26e7fc00053647eefc81f839094986a05eea44f25fe71fbcf3c7f3dc730fc31bbfc000ff6585f77c307c208284c3502e6ba12ce19a04c5c84d59a334148dc0b8170638297c224c0d0540091848244108cbd00e2038079842254cfba98ea491c3026d603fce2239a5ea73907a63a6690216da2724d21f2493d625137e0e629298fc6674fa7988632fdd823008b883a82d3f67c97a2ce7819584114110113f33e47a4b222d439301e4740da3f03b96f2df4f396b978fc7e7ef37878e84401fcd0881e0ef93d4ecf1fa3c5e2f17abceb7a7fcbe8234af39d0fcfe31cbf898f931f7efe6fe0562e9829837c698298a3c0937133a7f3a713f13f631f74e8be2e6ae642dfd3cc7d18fc18e53a6b4d13e798d7c6135a30a8f3cc3ce3cc3ce202773c63f5289449c3e9427b5e43eb82b4bcc94e32770b8f9762870b727e67903942d217c180cbe00279ed9fc8f4933c8239468b047213de731176f3077633033c8b34820668705202e53df7db9ee3ce3d0fb8bc520c7a82504f25787814a061243618817ba26cfdfce94fb3c09efa1a3881e714e0044c8ba0d77180183d0d90ca4b8f773a669af4e06d7e1238822c87330e022c8d44b8c5030b4448304d4d07005e7386695f4e04ef82d1104398ce011248a19dc620183a1a418268703602e443c5e497d9e9c1f5472d26fe0009e5babe71ebb72221f9e8720a1342e1b01774e4f9f9c79f0175c8ec89cff81023447ef44971f9c495e9210ca478a28a6f318e088238089a7f1a39c2a097d233a4085121ee9e4d1a547f84671e0a408e4288fecdd599d95eadc268fe3d) (bKE 0x28a61e2c2e55b276261fd6fd5e75c71cdf1ec9f4bb4944800db5e47b07e7a4823c2242b0d6b3febbe57196186d9a279c51082190d150d03e7a200610ae885e79f7ebdf71cdad8d8d9b473e25bdd9a952da7a9749750fa86f9ea544ce4e14448d2441abe6b74ec4cff6c9cfd713963ec0ff3b263c45924e69909df1e285b8821e2440ab13a1d5578913f9e74a7478cf02f7c0d40476492c8891ac319c404015c890c45fbb132f9dc9c3d7f0e3dc0befb0e46e78a1281078be343b8c43ab57e4408f45251587d53cbe77270f5fc38f702fbec391b9e2849041e2f8c391bc621d5abf22047a2928ac40a7e4d1e9b485e11e767b0dafa43623fb016c4000311d04aa41501c55ee20401015c22215472c2e55b2762611fae3eb1c23c4708e11db1f9fe51e9bd16aca098337a7f47b0fd08f9c5ab081e698b2b11e9fff5bf539d71c73747a27de4908a26c8e4e1c3c0f20fce4804794084708734ddfadf57358c66f1e93dca45a74ba71e0f41f3a43e111a42d66e6b74ec4c27cf4bfa2e39f027cfc5980e253c93217236c116f005808471721a52f9fcf45d3d35c7c173c5c37bc02eb804d943d481774629a9e29b821f2088cc5071121c1140b88ff79a9ce9314e81f5f0154031ac48932324eb08703f0208e6486949eeefcfa35bafac96604381cee412ca04c06d299fdc4087200815c34a3e585cab64459f67476f60e668b198cc7ae173785c2e573f94fb09407e68e10b9b847a03cd0b79e1282cc9a05056285171e37ba8dbb2cd1fa34dd8f53a74d951fa8ec69372ea3d06a7b2ab4a140a411b90f90fdd17cf47ecf92e39f02f9f8b1220fa390e85c9b6088f4f220ba0108e5c87031cf25fe71f876f3c7f3dc730fc31bbfc000ff758f77c307c208284c3502e6b7cec4c7f267e7f8698639db1b057c84cb4fe423b20e32520150171e7f4a3f7e868863b326c9081fe4f9a4c10cd903c20af90b287bfa51fbf434431d99364840ff27cf3619b20786fc85341cf933cfc10055c57139a7d3e4189feec4c31fcfb870e5c3863000800302fe2ccdf257fc1d253e15cf71eb26377ddefa5c2bc570ae1bdb92608de7d2a543c9f0ac83a43882d0fa768715e50a1f4a95905132778e98efdefae1f1e1e2f7d2e795479f45e97169e79dae3e047d09196828490e07c05cf1fc7ef864385c0e064eff6e33cdce647297f839cfe441ca6a443402e4245)))) (bKE 0x2f888fa479b000784cc42743b12f8fc41bb5e119fc774cefe31f81fbd193507b8f0b71f9d0980097095da3f661709a1ba879fa374a71e3f02f783261563c2d4a726228bc10ccc1fb30b85d0ced39410e30c0f3b1379311fd30d5ae330e98c1af7067c9b2502a14788d710cf68db80f55655587755de4c47f4c356b8cc3a6306bdc19f26c940a051e233ccfa7b46dc07aab2aac3cb3e3a1391b6da39048a2648ecba1e491408c27793e9147a2a28ae103352a1c8177e13f9bb5a7be5ff97468ba14c468908c82260fa3e9010570c2cb8f351711073fedbfc279981fea6735f13c0cca753030183e330f88d3c478353a8c84f5313118de0f53889363dfed7e3cfcc0fe8ccd7dd08e8c08083c6c3c8c8d6d4d1d1dc8c48893cfc3a25f8384b5d58321588060095872d76267479bdc5f86f3704dd5cee8e3219e24e4a280415c0e3724b5d8ece2f829a090aeb110ebff479bdc5f86f3704dd5cee8e3219e24e4a220415c0e371b83daec76717c14d048575888b51fa3dbdcbf0bcf05bae7d1d909e29cf1408b871e9fdbb387e224aec436aee723bc75e9777b0988ce34020f8bca00b451e0e3051c15817223e1a4f1c7836613c826744a0080047d03d1f09067d40e138008819c8f9d891d791f88335bc51ecc6ec6b6dc210449a4952622ef06eaa384d26bccda1542c20059b35824e49fe854202486c4c02e25))))))))))) h (by decide +kernel)
theorem uCl5 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39:ℤ}
 (r0:bZBg x23 x12)
 (r1:bZAz x23 x12)
 (r2:bZAt x24 x12)
 (r3:bZF8 x24 x36 x23)
 (r4:bZCW x24 x12 x36 x23)
 (r5:0<=x26)
 (r6:bZGJ x26 x36 x12 x10)
 (r7:bZx x26 x36 x12 x10)
 (r8:bZBg x26 x18)
 (r9:bZAz x26 x18)
 (r10:bZJ0 x27 x23)
 (r11:bZGG x27 x23 x10 x21)
 (r12:bZBt x27 x23 x10 x21)
 (r13:bZBf x28 x10)
 (r14:bZBf x28 x27)
 (r15:bZCX x28 x10 x27)
 (r16:0<=x29+x20+x5)
 (r17:bZAV x29 x39 x4 x20 x5)
 (r18:0<=x30+x0+4*x5)
 (r19:bZBz x30 x34 x39 x0 x5)
 (r20:bZDS x19 x31)
 (r21:bZDW x19 x31)
 (r22:bZDS x20 x32)
 (r23:bZDW x20 x32)
 (r24:0<=x25)
 (r25:bZGJ x25 x36 x12 x21)
 (r26:bZx x25 x36 x12 x21)
 (r27:bZBg x25 x13)
 (r28:bZAz x25 x13)
 (r29:bZGk x4 x5 x14)
 (r30:bZFC x4 x5 x15)
 (r31:bZNN x4 x5 x15)
 (r32:bZDj x20 x16)
 (r33:bZDj x10 x17)
 (r34:bZAf x10 x17)
 (r35:0<=x10)
 (r36:0<=x21)
 (r37:bZE2 x10 x21 x33 x37)
 (r38:bZCB x10 x21 x33 x37)
 (r39:bZAy x36 x33 x19)
 (r40:bZBM x36 x33 x19)
 (r41:0<=x23)
 (r42:bZAz x23 x36)
 (r43:bZE8 x12 x22)
 (r44:0<=x37)
 (r45:bZDk x37)
 (r46:0<=x0)
 (r47:0<=1+(-1)*x0)
 (r48:0<=x39)
 (r49:bZCa x33 x11 x0)
 (r50:bZEv x33 x11 x0)
 (r51:bZAy x3 x11 x20)
 (r52:bZBM x3 x11 x20)
 (r53:bZBO x36 x23 x12 x10 x4)
 (r54:bZBM x24 x10 x4)
 (r55:bZCr x33 x19 x10 x4 x18 x3)
 (r56:bZAt x34 x28)
 (r57:bZHR x34 x5)
 (r58:bZBI x35 x29)
 (r59:bZEY x35 x30)
 (r60:0<=x19)
 (r61:0<=x20)
 (r62:bZBf x37 x31)
 (r63:bZAt x37 x31)
 (r64:bZBf x0 x32)
 (r65:bZAt x0 x32)
 (r66:0<=x5+x22)
 (r67:bZGb x19 x23 x10 x3)
 (r68:0<=x38)
 (r69:bZES x7 x22 x10 x4)
 (r70:bZDu x7 x22 x10 x4)
 (r71:bZBn x6 x33 x19 x5 x10 x4)
 (r72:bZB3 x6 x33 x19 x5 x10 x4)
 (r73:bZB9 x9 x33 x19 x38 x10 x4)
 (r74:bZBs x7 x8)
 (r75:bZA2 x7 x8)
 (r76:bZAE x6 x9 x8)
 (r77:bZAE x8 x6 x9)
 (r78:bZAt x11 x1)
 (r79:0<=x1+x11)
 (r80:bZPb x19 x4 x13 x1)
 (r81:bZJz x4 x5 x14)
 (r82:0<=(-8)*x15+x2)
 (r83:bZCV x1 x11 x19 x39 x20 x38)
 (r84:bZD5 x19 x39 x1 x11 x20 x38)
 (r85:bZAz x20 x16)
 (r86:bZI9 x22 x35 x11 x17 x1 x5 x2)
 (r87:bZHS x17 x11 x4)
 (r88:bZV x17)
 (r89:bZa x16)
 (r90:bZCu x17 x4)
 (r91:bZBP x25 x13)
 (r92:(0<=-1+(-1)*x17+(-1)*x19+(-1)*x11+(-1)*x4+(-1)*x39\/0<=x17+x19+x11+x4+x39))
 (r93:bZFM x15)
 (r94:bZBP x26 x18)
 (r95:(0<=1+(-1)*x14+3*x15\/0<=-2+x14+(-3)*x15))
 (r96:(0<=1+x23+(-2)*x12+(-1)*x18+2*x15+x4\/0<=-2+(-1)*x23+2*x12+x18+(-2)*x15+(-1)*x4))
 (r97:bZC2 x3 x20)
 (r98:bZIb x20 x4 x1 x38)
 (r99:(0<=x16+(-1)*x14+2*x15\/0<=-1+(-1)*x16+x14+(-2)*x15))
 (r100:bZEW x14 x15)
 (r101:(0<=-1+x24+x12+(-1)*x30+x5+x10+(-1)*x33+(-1)*x37+x22+(-1)*x4+(-1)*x14+4*x15+3*x35\/0<=(-1)*x24+(-1)*x12+x30+(-1)*x5+(-1)*x10+x33+x37+(-1)*x22+x4+x14+(-4)*x15+(-3)*x35))
 (r102:(0<=-2+x4+x14+x10+(-1)*x33+(-1)*x11+(-1)*x15+(-1)*x3\/0<=1+(-1)*x4+(-1)*x14+(-1)*x10+x33+x11+x15+x3))
 (r103:(0<=-1+2*x14+(-1)*x11+(-1)*x15+(-1)*x3\/0<=(-2)*x14+x11+x15+x3))
 (r104:(0<=(-1)*x0+(-1)*x5+(-1)*x11+(-1)*x20+x35+2*x39+(-1)*x15+(-2)*x23+x14\/0<=-1+x0+x5+x11+x20+(-1)*x35+(-2)*x39+x15+2*x23+(-1)*x14))
 (r105:(0<=-1+x23+(-1)*x12+x36+(-2)*x10+(-2)*x18+(-1)*x11+(-2)*x3+(-1)*x16\/0<=(-1)*x23+x12+(-1)*x36+2*x10+2*x18+x11+2*x3+x16))
 (r106:bZPL x3 x20 x14)
 (r107:(0<=-1+x36+(-1)*x12+(-1)*x18+(-1)*x13+(-1)*x33+(-1)*x11+(-1)*x20+(-1)*x16+(-1)*x15+x14\/0<=(-1)*x36+x12+x18+x13+x33+x11+x20+x16+x15+(-1)*x14))
 (r108:(0<=2*x4+2*x5+4*x14+2*x10+(-1)*x17+(-1)*x3+x11+x20+x0+x7+3*x15\/0<=-1+(-2)*x4+(-2)*x5+(-4)*x14+(-2)*x10+x17+x3+(-1)*x11+(-1)*x20+(-1)*x0+(-1)*x7+(-3)*x15))
 (r109:bZDZ x12 x3)
 (r110:(0<=x24+(-1)*x36+x3+x10+x18\/0<=-1+(-1)*x24+x36+(-1)*x3+(-1)*x10+(-1)*x18))
 (r111:(0<=x23+(-3)*x12+x36+(-1)*x10+(-2)*x18+(-1)*x11+(-1)*x16\/0<=-1+(-1)*x23+3*x12+(-1)*x36+x10+2*x18+x11+x16))
 (r112:(0<=-1+x24+(-1)*x36+x10+(-1)*x17+(-1)*x33+x19+x20+x15+(-1)*x16\/0<=(-1)*x24+x36+(-1)*x10+x17+x33+(-1)*x19+(-1)*x20+(-1)*x15+x16))
 (r113:(0<=-1+x24+(-1)*x36+x10+(-1)*x33+x19+x20+x15+(-1)*x16\/0<=(-1)*x24+x36+(-1)*x10+x33+(-1)*x19+(-1)*x20+(-1)*x15+x16))
 : False := by
 have r:present (jYZ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39) uAWI:=⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨r15,r16⟩⟩,⟨⟨r17,r18⟩,⟨r19,r20⟩⟩⟩,⟨⟨r21,⟨r22,r23⟩⟩,⟨⟨r24,r25⟩,⟨r26,r27⟩⟩⟩⟩⟩,⟨⟨⟨⟨r28,⟨r29,r30⟩⟩,⟨⟨r31,r32⟩,⟨r33,r34⟩⟩⟩,⟨⟨r35,⟨r36,r37⟩⟩,⟨⟨r38,r39⟩,⟨r40,r41⟩⟩⟩⟩,⟨⟨⟨r42,⟨r43,r44⟩⟩,⟨⟨r45,r46⟩,⟨r47,r48⟩⟩⟩,⟨⟨⟨r49,r50⟩,⟨r51,r52⟩⟩,⟨⟨r53,r54⟩,⟨r55,r56⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r57,⟨r58,r59⟩⟩,⟨⟨r60,r61⟩,⟨r62,r63⟩⟩⟩,⟨⟨r64,⟨r65,r66⟩⟩,⟨⟨r67,r68⟩,⟨r69,r70⟩⟩⟩⟩,⟨⟨⟨r71,⟨r72,r73⟩⟩,⟨⟨r74,r75⟩,⟨r76,r77⟩⟩⟩,⟨⟨r78,⟨r79,r80⟩⟩,⟨⟨r81,r82⟩,⟨r83,r84⟩⟩⟩⟩⟩,⟨⟨⟨⟨r85,⟨r86,r87⟩⟩,⟨⟨r88,r89⟩,⟨r90,r91⟩⟩⟩,⟨⟨r92,⟨r93,r94⟩⟩,⟨⟨r95,r96⟩,⟨r97,r98⟩⟩⟩⟩,⟨⟨⟨r99,⟨r100,r101⟩⟩,⟨⟨r102,r103⟩,⟨r104,r105⟩⟩⟩,⟨⟨⟨r106,r107⟩,⟨r108,r109⟩⟩,⟨⟨r110,r111⟩,⟨r112,r113⟩⟩⟩⟩⟩⟩⟩
 exact (bk 87 uCql (bk 76 uCqm uCqn)) (load r)
private def u5C : RArray Formula := (b 58 (b 29 (b 14 (b 7 (b 3 jVmX (b 5 (b 4 (l (q (a jVdf jVR))) (l (o jVc2 (q (a (a jVf jVAW) jVU))))) (b 6 jVCT (l (q (a (a (a jVV jVAW) jVI) jVB)))))) (b 10 (b 8 (l (o jVCv (q (a (a (a jVs jVAO) jVN) jVD)))) jVzG) (b 12 jVzH jVzI))) (b 21 (b 17 (b 15 jVTN (b 16 (l jVmY) (l (q (a (a jVd jVAM) (v 4)))))) (b 19 (b 18 (l (q jVmZ)) (l (o (q (a (a jVw jVAd) jVY)) jVma))) (b 20 (l (q (a (a jVa jV4) (m 4 jVAM)))) (l (q jVmb))))) (b 25 (b 23 (b 22 (l (o (q (a (a jVy jV0) jVRv)) jVmc)) (l (o jVMH jVDA))) (b 24 jVBv (l (q (a (a (a jVv jVAW) jVI) jVW))))) (b 27 (b 26 (l (o jVCX (q (a (a (a jV9 jVAO) jVN) jVx)))) jVXM) (b 28 jVfO (l jVmd)))))) (b 43 (b 36 (b 32 (b 30 (l jVme) (b 31 (l jVmf) (l (q jVdH)))) (b 34 (b 33 jVaz jVa0) (b 35 jVIt jVCU))) (b 39 (b 37 (l (q (a (a jVfT jVFC) jVAU))) (b 38 (l (q (a (a (a jVD jVx) jVDg) jVAK))) (l (q (a (a jVAO jV5) jVAs))))) (b 41 (b 40 (l (q (a jVRk jVAt))) jVBy) (b 42 (l (q jVbq)) jVXQ)))) (b 50 (b 46 (b 44 jVFA (b 45 jVXG jVA9)) (b 48 (b 47 jVBh jVGZ) (b 49 (l (q (a (a jV3 jVAD) jVj))) (l (q (a (a jV5 jVAH) (v 0))))))) (b 54 (b 52 (b 51 (l (q jVmg)) (l jVmh)) (b 53 (l jVmi) (l (q (a (a (a (a (a jV5 jVi) jVB) (v 4)) jVZ) (v 3)))))) (b 56 (b 55 (l (q (a jV0 jVz))) (l jVl7)) (b 57 (l (q (a jVFe jVCg))) (l (o jVFK (q (a jVAR jVd)))))))))) (b 87 (b 72 (b 65 (b 61 (b 59 (l (o jVFK (q (a jVI6 jVa)))) (b 60 jVBe jVB1)) (b 63 (b 62 (l jVi1) (l jVmj)) (b 64 (l (o jVDW jVzJ)) jVEK))) (b 68 (b 66 (l (q (a (a (a (a jVBE jVAk) jVb) jVAG) jVBk))) (b 67 (l (q (a (a (a (a (k 4) jVAh) jVO) jVAA) jVBq))) (l (q (a (a (a (a (a (v 6) jV5) jVAs) jVE) jVB) jVAu))))) (b 70 (b 69 (l (q (a (a (a (a (a jVQ jV3) jVAt) (v 5)) jVD) jVAl))) (l (q (a (a (a (a (a (v 9) jV5) jVi) jVAS) jVB) (v 4))))) (b 71 (l (q (a (a (a (a (a jVC jV3) jVh) jVAB) jVD) jVY))) jVME)))) (b 79 (b 75 (b 73 jVO2 (b 74 (l jVRG) jVNF)) (b 77 (b 76 (l jVUe) jVK8) (b 78 jVK9 jVLA))) (b 83 (b 81 (b 80 (l (q jVmk)) (l jVml)) (b 82 (l jVmm) (l (o (q (a (a jVJc jVAs) jVF3)) (q (a (a jVJc jVA7) jVFM)))))) (b 85 (b 84 (l (o (q (a (a (a jVAt jVF4) jVe) jVG)) (q (a (a (a jVh jVAM) jVl) jVAS)))) (l (o (q (a (a (a jVBO jVCc) jVe) jVG)) (q (a (a (a jVS jVAB) jVi) jVAd))))) (b 86 (l (q jVdI)) (l (q (a (a (a (a (a (a jVc9 jVAC) jVJ) jVAo) jVe) jVAv) jVH)))))))) (b 101 (b 94 (b 90 (b 88 jVHz (b 89 (l (o (q (a (a jVG jVe) jVM)) (q (a (a jVDn (v 1)) jVo)))) (l (o (q jVM) (q jVFp))))) (b 92 (b 91 jVEI (l (o (q (a jVQ1 jVI)) (q (a jVOu jVN))))) (b 93 jVmn (l (o (q (a (a (a jVEX jVx) jV3) jVAK)) (q (a (a jVfT jV5) jVAU))))))) (b 97 (b 95 (l jVfQ) (b 96 jVmo (l (o (q (a (a (a (a (a jVy jVj) jVAv) jVWS) jVAM) jVR)) (q (a (a (a (a (a jVIf (v 0)) jVA8) jVPe) jVAd) jVU)))))) (b 99 (b 98 (l (o (q (a (a jVE jVAM) jVR)) (q (a (a jVEJ jVAd) jVU)))) (l (o (q (a jVq jVAX)) (q (a jVG1 jVAe))))) (b 100 (l (o (q (a (a (a (a (a jVFU jVE) jVk) jVJ) jVi) (v 4))) (q (a (a (a (a (a jVI (v 5)) jVL) jVG) jVh) jVY)))) (l jVbl))))) (b 108 (b 104 (b 102 (l (o (q (a jVLE jVJ)) (q (a jVAK jVG)))) (b 103 (l (o (q (a (a (a (a (a (a jVR jVc) jVAM) jVG) jVq) jVEi) jVO)) (q (a (a (a (a (a (a jVGA jVr) jVAd) jVJ) jVK) jVD8) jVb)))) (l (o (q (a (a (a (a (a (a (a jVc jVI) (v 5)) jVDf) jVT) (v 1)) jVi) jVAd)) (q (a (a (a (a (a (a (a jVGc jVN) jVE) jVDj) jVg) jVe) jVh) jVAM)))))) (b 106 (b 105 jVCb (l (o (q (a (a (a (a (a (a (a (a (a (a jVUO jVFw) jVO) jVAh) jVD) jVAl) (v 6)) jVi) jVe) jVAX) jVWS)) (q (a (a (a (a (a (a (a (a (a (a jVUP jVEm) jVb) jVAk) jVB) jVAu) jVQ) jVh) (v 1)) jVAe) jVPe))))) (b 107 (l (o (q (a (a (a jVSG jVK) jVI) jVEi)) (q (a (a (a jVSF jVq) jVN) jVD8)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (k 3) jV3) jVAD) jVFw) jVO) jVF) jVD) jVAl) jVBs) jVDf) jVDZ)) (q (a (a (a (a (a (a (a (a (a (a jVBE jV5) jVAH) jVEm) jVb) (v 7)) jVB) jVAu) jVBR) jVDj) jVDY))))))) (b 112 (b 110 (b 109 (l (o (q (a (a (a (a jVD jVAz) jV5) jVM) jVr)) (q (a (a (a (a jVDV jVAo) jV3) jVo) jVc)))) (l (o (q (a (a (a (a (a (a (a (a jVJT jVJ) jVFw) (v 7)) jVB) jVAu) jVBs) jVDf) jVDZ)) (q (a (a (a (a (a (a (a (a jV5 jVG) jVEm) jVF) jVD) jVAl) jVBR) jVDj) jVDY))))) (b 111 (l (o (q (a (a (a (a (a (a (a (a (a (a (a jVce jVAA) jVAL) jVFC) jVAH) (v 0)) jVAV) jVE) jVF) jVAl) jVi) jVM)) (q (a (a (a (a (a (a (a (a (a (a (a jVcd jVAG) jVAP) jVDg) jVAD) jVj) jVAr) (v 5)) (v 7)) jVAu) jVh) jVo)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 4) jVl) jVc) jVD) jVg) jVAL) jVj) jV5) jVE) jVAB) jVF) jVAl) jVAs) jVe) jVEi)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVBU jVS) jVr) jVB) jVT) jVAP) (v 0)) jV3) (v 5)) jVAS) (v 7)) jVAu) jVAt) (v 1)) jVD8)))))) (b 114 (b 113 (l (o (q (a (a (a (a (a (a (a (a (a (a jV9 jVx) jV3) jVG) jVS) jVAB) (v 4)) jVe) jVIh) jVAX) jVAC)) (q (a (a (a (a (a (a (a (a (a (a jVKr jVW) jV5) jVJ) jVl) jVAS) jVY) (v 1)) jVG3) jVAe) jVAR)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 4) jVGM) jVAP) jV9) jVx) jVHe) jVEA) jVAg) jVBO) jVAj) jVD) jVg) jVAH) jVP) jVO) jVAh) jVe) jVM) jVCc)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVBU jVIo) jVAL) jVv) jVW) jVGN) jVCg) jVAi) jVA7) jVAn) jVB) jVT) jVAD) (v 3)) jVb) jVAk) (v 1)) jVo) jVFM))))) (b 115 (l (o (q (a (a (a (a jVG1 jVi) jVI) jVj) jVP)) (q (a (a (a (a jVq jVh) jVN) (v 0)) (v 3))))) (l (o (q (a (a (a (a (a (a (a (a (a jVAL jVb) jVP) jVG) (v 0)) jVD) jV5) jVE) jVq) jVo)) (q (a (a (a (a (a (a (a (a (a jVVM jVO) (v 3)) jVJ) jVj) jVB) jV3) (v 5)) jVK) jVM)))))))))))
private def bKF:=tree85 d (fun i=>[JAf,JAg,JAh,JAi,JAj,JAk,JAl,JAm,JAn,JAo,JAp,JAq,JAr,JAs,JAt,JAu,JAv,JAw,JAx,JAy,JAz,JA0,JA1,JA2,JA3,JA4,JA5,JA6,JA7,JA8,JA9,JBA,JBB,JBC].getD i JAf) (fun i=>[(uL9),(uB),(uE),(uS),(uJr),(uA9),(uAu),(uU),(uZ6),(uJp),(uCG),((fun t=>jU (t%268435456) (t >>> 28))),(uGL),(uBj),(uHV),(uI6),(uU5),(uJG),(uFk),(uOX),(uFX),(uKF),(uHC),(uJh),(uFj),(uCY),(uDt),(uNB),(uRO),(uAU),(uVO),(uMQ),(uCy),(uHi),(uDq),(uEw),(uDo),(uPn),(uE2),(s 4 9 18),(uFS),(uBh),(uAZ),(uHy),(uV1),(uZ9),(uIb),(uSR),(uCH),(uS1),(uP8),(uNt),(uBr),(uZQ),(uC6),(uHh),(uCj),(uEO),(uDO),(uDu),(uGD),(uBK),(uAt),(uJa),(uIF),(uQZ),(uJ3),(uRc),(uNz),(uEP),(uTj),(uVW),(uBB),(uBs)].getD i (uL9)) (uL9) 7 6 7
private theorem uCqo {c:Context} (h:known c (follow u5C.get 74 false)) : False :=
 Gap74.udp (d 57 (bKF 0x15d6570117c53e7c09848a61dc1273020a80e2b7c221a120a020d) (d 87 JAf (d 94 (uB 0x50d0497) (d 58 (d 89 JAl (d 92 JAh JAm)) (d 93 (uE 0xb047404062) (d 88 (bKF 0x543d7d88fd1d493058303fe7a3f26691c1a7fa38c8f44123c80d0529a0b0882f2680fe9002d102b34ae1443430230bf6c7fe27d33e1c0cda7069fe8e3a7832cbc80d051ba82bda87f8168a95c4f2124342e210be4924f22f93333834b1b0b3178b37fa206790239a38ba38b8995c8015e1a96f717fc57e99273c93849c2fed8bf7ef093c14e14f244d09c28141e53dfc9be4afa6f97c927ae40d29d2894662a95e13f67d5f398f19d7ce7d24189897488f8a69e82201f07d0202be1914e303f8a1cd163916f8b8601f644813e2503014315dee0a922ce1813e7e73471a1e3c601ec10030fa17f2bb781420ce0e23522168bf24ff4f8fc8d06723815c95e0572f12bc0ae4e257d011c6421bb5c6e234fb015e1f0fe59716c30ffc17a83c381a191841f7d1cfc068293c13fd83fc0b45e288f62124342a1d8beffc9f59f0e066e06797be8e3e068034146ea0af6a3fc0b454ae4f21b12e311fc27f99ce9867023e899c73f46053c290a608c8c89402874c5ea1e127f0f0b31ceae8c0ca94228ce2891e6a12321f8278139b3813bb9cc19e2ae688272e0b9ac2e4f3e7822be0e445261d0bfe97ca11d144810e852b80a10f3124ff4f8fc8d06723815c8ae362f12bc0ae4e257d011c6421bb5c6e234fb015e1e8feff4f8fc8d06723815c8ae3622b92bc0ae4e257d011c6421bb5c6e234fb015e1f0ff24ff4f8fc8d06723815c95e362f12bc0ae4e257d011c6421bb5c6e234fb015e1e8feff4f8fc8d06723815c95e3622b92bc0ae4e257d011c6421bb5c6e234fb015e1f0fe213054042208021880310b80b8ee3e2c7c0c4c0c1cf3c6182e2a0a205160f8be10767e5a32a0ed1785c1765e8526c92023c0950224797c21c9ae2198de1a62305a3d31247e5a32e0dc3160cf833ea08b30e28ba3b5f20109157e21686f8184fc4948b87c51c046ee160952e32d342e50fc20a2451e130be5f479f8884cca132704f52c0a6b05908160459aa4cef0aa8ea3bcd0e5521d8cf3e27e1704c9314c13f339c66001e101cee85783ac0278802028ae210504281e8bffc50e4dd387fbc38ff1e8c78f26284fb93278d1789742411593a1a0ae584b486210890bc1d8e34d1c7ea7e413650722f1139568154b3f9b08a848ce1c09f2487f788dc3a9c2f1c65b147b2c522c341590e8a32aba16e2bb21a08f25611252e4042108980907f247e5a32e0dc31e0cf833ea08b30e28ba3b5f20109157e21686f485984fc523a3bf0bcb2768c67de1c7f8f463c7974488bb9278c9ba66edc11724c0d39ba1f05e4a69f04f13367133f39f8c33cdcc844598cc262719a2c4e8f3fcf04521115e621f04e3f9471fc75c37c3e71e3e0fcc0fae513e5e993c71792f0a11593a1a83e4253) (d 21 (d 92 JAh (d 22 (d 90 JAt (d 83 (d 97 (bKF 0x149303c30488b25f5fc434c70c31fd71fc9af6d905da869e6aa7144fce002d0415f21aa6e44debe887c446e3e074e4e3f522258444ece86213a5f243e6f478c902c619e59e8f9cc2172c71d31cd79e2842be21723e8325f6f8b3482cc63f58fc9bee3c417d6739d67215e70b8df21724e7a3c312df37a3c6481630cf0d32c8f27b085cb1591cd79e28488ae1723e7cde8f192058c34d32c8f27b085cb1591cd79e28488ae16a2f24f9bd1e3240b18678e19e8f9cc2172c71d31cd79e2842be217a1e83247dbe3cd20b318f525d4ba59e20beb314aa30f5e70b8dd21720e7a317d643d349d3eba070f8609c71f0b040beb2878f9320ac1710660c2252e1a0be9a4e9f5d0387c304e38f858205f5943c9c950560b87e161fe3c31d5fc8980f6807a0b7a619e23ed25510f088c0c22faa92ce0e234321c0befc45864c5bc79820fb45851e0c1ee103c64ce389fac98b061d4e0892fa0f875365d9ff320109516abd172190df9c713f593160c3a9c1125f41f02f68bb3fe640212a2d57ae2188df0eb70c8e4a80466240444c880c1de1a3d64103b1363f4ff930f4c26063d3ac088458a4d264a3385d020a0f4cbc417308e17050de2a72239ce5f89fd3ff31079bc1e027e9fe0321904f4f2789c7e873317c6b4180700ec13d0672219be10679bf5a6598f83c0f63ce6105a7e7867af8a107f962159afe6e73f22f0276e027567e9e1e7e24f68484e4e2270e8ee6ebe8a8487ee4621e99f6410bc9a7f3ff70fe3813e986e14504f75ce20f98032d183f979172b0c3613c0fa1232534228bebc9b7e9fce1ee1c0de3daf02856a74e4c991ac61ee5e22e28c18deaa21c98e31c605e05e0ba0ffe5ee29711718acbfcb80202be1497e37) (bKF 0x130486559395d2609848240e0a724fe2989a6a732e42c591dd5216afe8c9cde931080c08153a70e7da1f92224536409125e208055739dd120a334381f0bf4925133d7e42918421fac3f135cda3ea4c72a8c427b350f2162ef137afa21f111b8f81cdc7e4e48a52c222767434a1425e1189657c3d3fcee197465c7974b72e2663e67c127064d0dcdf4c8a217adeb9f9d0686076973132cf88e540892ee6e5c3a0a1252c160bf78efca01803698678882040c008218008d278de1021514f2e388de1a209e602460a701388f9ca1814f0727293b81bcc8420a1aacf7d89643c30aaa29a5714606ff32086808d2921272c882482330822328422d49e8de25421babf004290484042685288826a60820d2ae1b256448c9bf4b97d424d03d4a92e9fcacc39308422f316eef215a9e9ef41098123c5852e29f2d0f880ccd4c8ec8720a1252c168be49b60f94144914704f04f649f903a0208299d43e213a8e39f8408a1a99887c4e37271e11c9888ee863a0a1252c160be482d282c230150a0512a09c2e59522e0426c308796214a7f649255ef8d04241421383c49f42b0461510f2a20c3451e150be29)) (bKF 0x149303c48308a11f5fc3cd6318cbe4f18f3ede45ad09723cfc671e7e7007420fe87a1ab5ec27d7fc4f263e62626fc9e93d399023a9aa139b5938f3fce000372300403e743220b4f2431f5fc435c30c31fd71fc9af6d905da869e6aa7144fce002d0415f21aa6ff5fcc35c30c31fd71fc9af6d905da869e5aa6924fce002d0415f21aa6ef5f443e22371f03b138fcc48952c222767432a1325f243edf166b18c63f58fc9bee3c417d6739d67215e70b8df21724ebb243c303e6f478cb0c30cd25525c96c2172c61521cd79e2842ba21723ff37a3c658618678e19e8f9cc2172c71d31cd79e2842be21721efb7c79ac6318f525d4ba59e20beb314aa30f5e70b8dd216a0e3c30fafc598fc63369f01ee3c417ce32925926213e70b88564a17a4ec2bb31243c31f6f8b34b98c63f58fc9bee3c417d6739564942bce1710af21833e3e6f478c9718619e59e8f9cc2172c71d31cd79e2842be21723ff6f8b34b98c63f58fc9bee3c417d6739d67215e70b8df21724e3c30fafc59a3cc63369f01ee3c417ce32925926213e70b88564a1833e7d7e3cd1e6319b4f80f71e20be7194928928f3e70b88564a1824e3ebf1668f318cda7c07b8f105f38ca494992909f385c6e4a1824f2c3c31f37a3c64b8c30cf0d32c8f27b085cb1591cd79e28488ae1723f24b2313ed7c9e13cae1384e139ec33d34cb09e979f142e4e8f84ef24e98bbc7abcf0bc51593a0e3243e278be41f37a3c64b8c30cf0d32c8f27b085cb11a10d79e28fe16a2e303c7cde8f192e30c34d32c8f27b085cb1591cd79e28488ae16a2f07cde8f192e30c34d32c8f27b085cb11a10d79e28fe15b2e3d24b2c4fb5f2784f2b84e1384e9b3d34cb09e979f142e4e8f84ef24e98bbc7abcf0bc51593a2331fc17cc7a2f1648e2c2c2d2d2cac8bc97b2225b2b11695479e4a6002002be1db0e39))) (bKF 0x1657c3c30eaa2e2103c303f3f9d921c98707b43a222f48784782c78c975701720f9787a0c125341c8bee4fd3f4d187169f040ba34e0c7fcbe14101ff2e2143aefe7f3b243930e0f6874449e90f08f098f07a757017820da787a0c125341d0be1a3c30da10738e18b46dd3873e4c810264c5a7361cdabb00a081fb2e217b9efd6cd249686fccc2bdac25cac4eb1ba5fc1f594936ab297952af26a9548a6b23f8241235a49243eda4ba1062538288be2f11c638177a3f18f18c7b2f07a3e578208728a2b8f21638e32880e294b8e2741464608cf39bc80eb7e6b960bcb2766dc9b871ee3cfa24c8d59378c97824c99367e1819364c7cd19a1f36eca1d))) (bKF 0x58118965708fd7f521626b047569657042f11b1051b87d428a898bc487523152105252a1e8be12f91eae161505a2d8af0ae0aecae90425892d20373a840602043aa00487a88c2a220c9e47e1267c221f4f811ea5120934898c5c8eb62fb341044024bb15ee0743d89a21fc8f897d6570bd7eee6713c1797208f1348f47c9524f013c7a133fe12fd303c310b1d243fd1e4718e9a0ae45702b907c95e05720792bd4411f40bf05e42f3a07f6015e122352e230bf6d024970fa1221961807864ce9c10f0c79f0e242110acc7a5e1347f7f8e338986c264d32627d13f09f49f827d9c93f8e421180cb74993c4de2712293bcb9c042e3218fee9b22a46ef324470c383468c7833e0cf8f04408ed1b316674015e1445f1c49483d682ec714c438107e47e0132a88707f10b2126e863f8712e16c4e30ff8f238313434ff4742201a0a53416110bc9a07f48016882b34ae124342c1e0bf6c7fc4f05f13f0e1e0e02f6e4f743270b4706063f5bf93dc9898ae2721b96f706bf0c5c26f3263261367261aecd67e6a29612e08e72602402472e28e84638a846246326ae8e726424424ce2b43e123fe19c8e0c1c0d0d3fd1d088068294d7cc9143fa400b4fe12434281b0be5fc0cebf3382669826d380e7384e4184e3581c4211d319c8762c4765d4e0115e2042e391f4c481389491f98fc48ac49c8fe464919050014564e52e18c1e3fd1e4718e9a0ae4af01b915c95e05720792bd4411f40bf05e42f3a07f6015e122352e230be8441c2208021880310b80a40e1a8fa7f83b9f13f823c73b9747178af89bc8cb13cbc84aee0e8714c2105252a1e8bf697164102fefb04b89b82f552ec08bda11333e08315064cb978a1daf218adf7eee6713c17ae0b8bb5148f4ac94e5e218b8aa133fe3d4811f0fc8f19e1b0f83c0f67ce62e59438e786398f4f10f962173be3043f6f8fd5e173cb85cefd7abcf44009a2f1161bc68f5f3a2e103ed121c3eec3fb3e1fa9e139e4e1383ffa7a9e7c2005d13c3af362ef1e9f3c2e103fd321ebde10830404c74e54c7e0f81f63e7995e4520f3e1060a2f943f2e218bce3f22c668649e986788f62a48e0086102085f10e902153be20c406c07c0f417fc7dc615a18212fd6fe0e13422148be127249)))))))) h (by decide +kernel)
private theorem uCqp {c:Context} (h:known c (follow (follow u5C.get 74 true) 87 false)) : False :=
 Gap74.udp JAf h (by decide +kernel)
private theorem uCqq {c:Context} (h:known c (follow (follow (follow u5C.get 74 true) 87 true) 93 false)) : False :=
 Gap74.udp (uE 0xb047404062) h (by decide +kernel)
private theorem uCqr {c:Context} (h:known c (follow (follow (follow (follow u5C.get 74 true) 87 true) 93 true) 57 false)) : False :=
 Gap74.udp (d 89 JAg (d 92 JAh (d 95 (d 4 JAi JAk) JAj))) h (by decide +kernel)
private theorem uCqs {c:Context} (h:known c (follow (follow (follow (follow (follow u5C.get 74 true) 87 true) 93 true) 57 true) 94 false)) : False :=
 Gap74.udp (uB 0x50d0497) h (by decide +kernel)
private theorem uCqt {c:Context} (h:known c (follow (follow (follow (follow (follow (follow u5C.get 74 true) 87 true) 93 true) 57 true) 94 true) 98 false)) : False :=
 Gap74.udp (d 22 (d 90 JAt (d 18 (d 95 (d 4 JAi (uA6 0x84a0a10227ca1448508175c75111)) (uAZ 0x82482420212f24292421353021)) (d 4 (jU 5308944 0xfb9e583260c3bcf4c8ac321d9b5101) (d 25 (uEv 0x1f7e7a2c6986082fe7cd02084045074006dbc4) (uAu 0xfdf9f45c74e1c1837f3f3a1224500932247a102ddbc901))))) (d 4 (d 18 (d 25 (uFS 0x1f7b61a618687c13d12474c002c2a8ff24f37a449) (d 58 (jU 5315214 0xfabe1a618e7fcf549f893973a449) (d 21 (d 12 (uNj 0x3d5ce290850f01d041a440338043a80c229) (d 15 (uML 0xfd7434c31dff3082534c49d2f8a2ba449) (uA2 0x7d5cb1a618687c12085474c604e11904901420ae49))) (jU 5311122 0x7d53d89ccd09e028452208748a21404e03)))) (jU 5308943 0x3f583260c3bcf1c5915865db5101)) (d 58 (jU 5315215 0xfabe1a618e7fcf549f80132e74b1) (d 21 (d 15 (uFy 0xfd7434c31dff3082534c009a5f14574b1) (d 12 (d 25 (jU 5280410 0x7d5960e4c7072287454427933c10b86c0a202751f23d) (uVT 0x3f565c1e4c783cc687a569493e4cf8143d28da158c227ac7d485)) (uF7 0x1fd761d3871effcc91269d38252357ca9227f44861))) (d 25 (uHh 0x1f572c0f0703884fe7b2883f094c0190e4) (jU 6331028 0x7eae5c0f83c0f01c077f3eeb28fc338da13a1e41)))))) h (by decide +kernel)
private def bKG:=tree85 d (fun i=>[JAh,JAl,JAm,JAt,JA3,JBD,JBE,JBF,JBG,JBH,JAo,JAp,JBI,JAs,JBJ,JBK,JBL,JBM,JBN,JBO,JBP,JBA,JBQ,JBR,JBS,JA5,JBT,JBU,JBV,JBW,JBB,JA4,JAq,JAr,JBX,JAx,JAi,JAy,JA0,JA6,JA9,JBC,JA7,JA8].getD i JAh) (fun i=>[((fun t=>jU (t%268435456) (t >>> 28))),(uAd),(uDK),(uJY),(uCk),(uAf),(uGp),(uCj),(uWF),(uIw),(uMC),(uFT),(uIG),(uME),(uFS),(uYs),(uHC),(uE1),(uKh),(uFg),(uEw),(uO7),(uZv),(uBK),(uAD),(uB4),(uBi),(uAv),(uSw),(uGP),(uCQ),(uCy),(uBX),(uMb),(uIr),(uLL),(uAt),(uMH),(uEL),(uDp),(uJX),(uCG),(uCB),(uP5),(uFe),(uBQ),(uGD),(uOL),(uDu),(uGq),(uCH),(uFB),(uFZ),(uGn),(uSX),(uDM),(uEk),(uD3),(s 5 10 13),(uOv),(uAn),(uE0),(uKF),(uFk),(uGJ),(uLX),(uTm),(uIP),(uCr),(uF7),(uBq),(uA8),(uEM),(uMg),(uDD),(uOk),(uBW),(uVt),(uZx),(uH0),(uF4),(uRT),(uFG),(uLI),(uYo),(uDA),(uFo),(uHj),(uFJ),(uEF),(uFE),(uD1),(uHm),(uRE),(uXF),(uTH),(uK4),(uF5),(uJb),(uWV),(uaV),(uEP),(uQA),(uNx),(uBA),(uGN),(uHM),(uDt),(uAe),(uCR),(uS),(uGB),(uEZ),(uBs),(uJ0),(uHy),(uHk),(uVp),(uGO),(uC4),(uHn),(uGE),(uDP),(uDw),(uZz),(uLK),(uG9),(uCm),(uHr),(uE6),(uBC),(uTl),(uG3),(uET),(uZd),(uGw),(uC7),(uJl),(uCS),(uEb),(uNG),(uBB),(uDT),(uBn),(uJ1),(uDq),(uQZ),(uC6),(uHf),(uKl),(uGv),(uFC),(uEe),(uCa),(uH7),(uBI),(uN1),(uVS),(uK9),(uQF),(uEY),(ua2),(uIk),(uBz),(uVW),(uJo),(uE7),(uHs),(uQT),(uAu),(uIa),(uKz),(uSk),(uVU)].getD i ((fun t=>jU (t%268435456) (t >>> 28)))) ((fun t=>jU (t%268435456) (t >>> 28))) 7 6 8
private theorem uCqu {c:Context} (h:known c (follow (follow (follow (follow (follow (follow u5C.get 74 true) 87 true) 93 true) 57 true) 94 true) 98 true)) : False :=
 Gap74.udp (d 58 (d 92 JAh (d 89 JAl JAm)) (d 12 (d 22 (d 90 JAt (d 92 JAh (d 83 (d 73 (bKG 0xa42a87ebf8f9c7f1c736cf907d3e7947d528927091e7e728c009c90c8178f08887ebf8f9c7f1c736cf907de3ca25f9e39449ad42e7e725ca41272686e09c92409dbe4c81f04105e06207c452e4e0fc2842f09766bb90c2d03e3d7c723e225e63e88e9cfcc478919f33b76212017b0b21fcec4e4f03d498b7e3f9f4e1212a9181fbbcb804e550b0079a2f8d04241421381154898d2409897830d14704c01c69be1410905017cc9c08aa44c69204c4bc1868a3c2900e0f) (bKG 0x59150411fabfccc2e97023cc40a8ff815447454508be124f051b4be523a814c23a17c87e3bd7e7fb13c0ba852c170b941087a2301f97846006c2e1542d1cf303c5fd7ef02f322e17a2e305f179e5e997ae923ed725e33cf1fd7a2e90a9d397a1f0df7f3f68689639608eb8fe4f936020ad9e4d8f0bc1709869f90c06b8f2ff47e9c2d14ac0beac145d5cbdcfcc090959cdc0c9c9c79d788b89281d3dc87c33dfebf68689607d608eb97e7c5c082b679363c2f05c261a7e43018f48543d983a4811a06579d97ebf899c7b1c70ddf27d3e4ca303ca01144faecdf6e5121902f252161fdef0fd4f09cf2709c1ffd3d4f4c9c002e89e2779b1778f77cc9e081fe990f85f8430f5747ae859ac079a18fb89e27a4858985f118854269c8c1b678986c2dc57e066ffcce099a609a1e719d130000021c931ec1311d8b11dab27f613880400fc720c44715e48f87e478cf0d0e3c8f60802e508d0863d3c50fe1408f1ecc1dca983d9efcf179c33c343ce199e337e84a382b228a27cf40449670c453921915f8dcdaf36fda1f3af13b9f6c27710f86fe2e8b972e8b7a8bd34eee83f0c683643e6e2799e5f3a75c10f3f40d053bda168570c851c9108dc01de7e65fd7795caa2838a8989bb79893a93171a50f480919f4b5e63cc0c6a8c8cad244313e39e9e3aec540724ea5e87b723e1c11b111a0ed808f05a4660c124381b80715247c3f23c6786871e47b085c70c468431e9e287f0a047950f48631219670b472f563d5933b15b00bcc46e1f279390ace84a25c67397bd0f97e5787e57c2e4782f6f04b9688e6f3e9f14572642e11e326479ba3fc8bc599858ba1c5f2c00015c44e1d9cdd8c9dac8080ae621a84f79ba3fc8bc599858ba1c5f2c00015c44e1d0c5cae64ed64040670d043fe3f0e3d6002e2d79b1e7042b08341fd7e4bc0bbe02e99f1e7c991bb447e23e231d2bc1c66a402d00eff23b01f81f4171bb8fde386ba2c98bfa8240202be102342618807901e24c6c2326e3e570f95c16d02c61abcb3fc6319ae01cd32e20b170ec90c03bb63cac3cac4604082af87e8c426b00a3f9001a43ac8541bf28cb32120d0206026a31092194140ce590f29a9851e0a455d58dc29faa952f0f895aa56206125361800768b97cae1f2b8a446830e87a94411c1d2bd55d800348102bb10c82f8abf1f1cf338b8e095fdb3c401020af883c15c21e477f9f0b3b0b4b8be5881195893c6238da9a1b0000d90100fcd03509e3f8eff21f1cf87662cda87e7104cb88dc046116afd8001e4081fb2221c047fe3df90f19e1b639ea1ec1015c45c6bea87e157f0711a140bc038f3f23c6786d8e79259842e25c662ca971420ae2c84e0fc7e458cf0db1cf24b3085c4b8cc591785f146f1642806e53)) (bKG 0x14995a054104865581b65fafe2671ec71c377c9f4f932cca01144faecdf6e5121882f251bdefecfda3d38f1e3dfa7a5e7887276849917068c1123053e714eded390ecb38bdf7e5fa2e07b1e0781ffcf93eea1d50c389f9f470183a88304d0b06e01e607823ef7dbec6b18c63f393c63df5c42cfa4f3f094a579c2e20fe8f4332bffdefebfc4678ff1e3df9fbe3cd1a727e4fd1b13f9ccba10087dd13a1b94f92fbef9bd1632c30c33cb3d1f39842ba3a260af3c509053f10bc539af7ebf8f9c7f1c736cf907de3ca25e9e29449ad22e7e725ca41272687009c7a4890ca3661b797faffaa3e3de3e3e1e8e8e5cebe6fe626e211e99fe7a6011a13faef1f1113f5151568f44e23fa7cbebf1e6b38c6ef393c88c1fab3d7c7803a10af2151579ef3f5fea3a1f38e38feb97e8fde4f926c8f479345184fe7209e8a2af90e887bfbdfd7f88cf1fe3c79b73e60fdf1e68cff93278d89fce65d0804564e87253e5bd7bedf166b18c61f8c4f5a3d3c788570ae9c170fc2928ef5efb7c59ac63189e27ad1e9e3c42b8574e0b87e1413f2115d02a08240e9efbedf8b85e4e170b85ff4eaf4cb9f8c63f2f1cb8b57e65e742b410dc9ba77dedf0e1726161617fa6ae9967c447cbccb8eaf997381498624bff7bf6fd474bce38efd7bc9f27cf93c14c120c2bf3e5c006fae43324ebdf7e5fa2e07a3e0781e07ff3e4fba875430e27e7d1c060ea20c1342e1c8071e92983ef7dbec697318c7eb1f937dc788569c9a5295e70b885790bc7f92070b7bf3ee7e3386796e19c338673de9e5de96eb3d333a33333431b2ea3f2f92cf9c6064cf0d0c7a424b908a847cb77e7b9f783396c330cc333dd39774b6b3a666899328469773e5c8d679c409338508f4087c4a22f3de7ebfd4747e71c71fd72fd1fbc9f24d91e8f268a309fce413d1455f21d10f1fdefebfc467a3f3c78f36e7cc1fbe3cd19ff264f1b13f9ccba1008ac9d0ec83840fbdf6f8b34b98c6fd771e2127c38f403c2bce1710036ac85e3fc7defafc8d1e631bf3dc788493c9e496e27ce1715a8942c1ee4237)))) (d 88 (d 21 (bKG 0xf61485b1f4f5783c699617cb840fd787d38a10575c8466bdfa90b6607a7bf48e88d213a1e97b9c1426a2c1d00f24481c3dc77f82f8b9dc2e6ff4110985a277358ac622db85f081da39cfe2774f28244666922219ff63bf8d0b3b0b37f402060d0766a2a302db0bc30eaa119fc1da790129790eccb8c07a3bf1847046fc0428b1c3f850c1611d4416390e2c85a69cd728e078cf0ce3ac30cf24f2085c4fc273f80a10571e42d30f2530e4de55e0182401c1147208116140d807240ef71dfe09e2e97397a0884c285f313b9ac563113dc2f850ed46473f89dd3ca05532910ccfbd8efe342d2ce5d00818217983b35151813d85e1875508cfe0ed3c8094bc87865c4ea50c61a672c24aa63ce78ff137078845d4af9e871a42d31e6b94703c699cf58619e488f39042e23e139fc05082b8f2171877ea42de8efe07c73e1cdfd71e7c99f2245789fc277e17f81542012b9390d0bf8fa3df82f02f05d30cf5c79f2623e79224bc4de1bcff04a8915cdc86c5dca6fc2f05d31783cc7ec9c09a597c8fc9c9aec24c04f4853e42f2de21) (d 15 (jU 7408148 0x5f8bc2e917287b1fa5e058388bc94d5d08bc03057) (d 72 (bKG 0x11cfd6cff862af58f0e0686797be8e84403414a6be65ea3fa400b454ae5721b1ffa4b892a7e26793241cf25e1070a7b629c14edd212f825c25e2ca029048792f7726d92669b65b241eb58405d24933158fb9a808ca381e33c338eb1cf248788823e23e29f805784c7bdf27df84f262730ff3d33303534724f0be39108e67631738bb8115c20a4a503d00f3125fe9f1f91a0ce47057915c6c5e257815c9c4af422011c6976b8dc469f510015e1f8efff4f8fce99c8e0af22b80dc8ae4af02b903c95ea208fa05f82f2179d03fb00af0911a9711c03e96a6b3f5c6c6d6e526f0bcb927b7f7bdf0e1e164a1e09ea8c17c2f65e09ca39b0f4a0a6767fb51515d5c88279c531382e99b1985c7b00b8f7d3f5f8f7f3b06afd5cf578f972b469d2bfc1c04a544100fd4efe13c138ff0271f67bcf87fab46719011b91fe3600ae10425241b007a600180850474d5711a800c103001d154c1530d4c27f85f412c003a31f407d45205e8597a170195a0b061f487dc16cef980c268010841d1541900311508d0c05a84275ffc38399dde05edc7c0fefc1c9cae65e047a80863f5e5e3f77c6fc3a1215cc43e39e02a5c783e713e1f2f5343ea245c2712046dad00ae0e3252217007686a3004220b010250a9140234042e3516088e3c90acfe34f474ccb6582f471047d1156228e89d80578526feb78e50e4c65996f0e108c885544287226b0057c2736e6227) (d 111 (bKG 0x3f6e52496a5c7819bbef879e8e27e9cb474f494441444d010ec54f55dc95fd0915c8c872b7c07838a60f83cbebfa7d3e4673019d7e0cf24b8d999e09747037e81be333e05c5e971b8cc4e42fe02bc4a5ae1c6571cd962fe21e97297702e78c1dca1c38c17c9fbc37937ab783b89ffd3862973d665001e240e9fc43c43c6ac7efe6709f2ff2302cfc4838749424224204245404142494893560896380f2173f9cfef7ace735c6389e32d72bce06a1975ae47d0f591a057866afc50ecf33defd6abb843c10e0725c087358aee95f2afb57c8e37aa093f96c6f39a51fe93fae6faacd0674fc27efc5a56e3e9f3f2b323859c3d546a753479a98908e48e8a4802884c605128ad0ec267885406c222afe0e027925ed53bfbaec93d1fe427bdbe027924f2c59b16ec5acde80395bef260c9925390868b9924f2c7924e9e99cdeaefbb1f1f262c995e0d90b01a201e803b2df1cee31bc411178f2f6f70a4c393e269a80d1aa9814b57862a9e3e3d7eff5cfe0cd7e0cccea1e1be21ee1e9de0be0cf007030e1e45ee229ff1cae4fe8bf8170b19c4f53f9c1048643a27eef5afd065b95e2ffaac6b3acfc33000064c0cf298de6f95e41a4e57a780401f9e27826226297b8179b4df1ef29fcfbbe21f0582cf1370589e379c9f0f23c78f25c9bf27c8b0c8321f7cef7e7cfef4fc78b4c9325665d17947808b9a7bf18c42e3fff200105091a8ca20b1c10841f850858a1e7cfa7efc13ccc89f37ea63339b4c26660313ca624fce353acd8c463f796c43d4ff694c6f93f39478471a1e3c601ec10030fa17f16f4f1420ce162772419322fbeaff1c1985c31e2df5c79f5e8c0003f1bbe7cb9f85d7664082bb10e023f9babfc0bc599858b8bffb8bc39d80002b889e98bab993939d90103387081e3d9e7a7ea79e1e9f1cc2bd1e490001ee1f1eca474665f22e080cc354df6c3af7eda3a5cf0419963da67065c824c92f357135d994558218267a40e3215f7a7f3d9e9e3cdb0f3796ceacd63eb5586dc41d30cc0201e57c8bdb93c12f2e8f0393cd6a72b85c7865e0503316d2feefdf59a4dc9c263d1f132f93acd63eb4d88fc23e29d10a2113b92be2feb110f367db2ef8f10ba2911ed86cf8b095fd79fe78fa31e57063d9f7cfc7fd1c2bc5930110112fa4fbea00e5e4ce4e464e9e6c05c4843ee2e7c5023e1cfefbfcfbfabf17d2394768ebccd08085bd389b8bf9e162df15d797a9b11119b83f26a22a4f7f7dfe7dfd5f8be91ca3b475e6684042de9c4dc5fcf0372df2cbcbd4d8888cdc1bef011527df0fcfce99c758e7a0f03c4411f3be5f805784491c933b2291c4fa7df24f013aaa8d3a66c30684f8f2244be5193ca5c2d47e645ea587f6fd3e9fdb8200b1f0fc9f2bdbf4bc052960b4fd3c121804a79f20e0352c21007b85fb65c8efc7bfc2fb757270475cf4ccc7cd1dd1010acad99d991e722223a393991051b8087520fa4f9f8687e1fcefdf80027c9f5cbaf5e8d9c103e1d5885c8bd7e8afbeff82fcde57a4be8310cc342fcc6890242b8ae31a7ee9199e7f1b24491ee1ba92e44944e721c4bff73ff027e15fe2bfe0e21cc3ab2b88e2ffe55fc0a0142bc578c7197f894e158ef51e297e0f9fc7357f4288519702e7e3121f97fdcff8dc15fc57f8310cc3563e2317fe55f8180615c5718c65fc4be1b1dd5314be0f3f8cd5fa188632c0b3f1650b9913eceb7f813c6d36271c9f791e06f173d81008b71d99c5e227a391d26472b9ec8844571889083fcdd5fe05e2d2c5c60fbdc05e1cec00015c6d4c5d5cc9c9cec80819c3740e4f) (bKG 0x8eb67fe57ac7870343230c7df473f01a0a4f057f51fe05a2a572b90c993bf4c5c4922d21a9af2be4df0f503e35450a4d22f0fa4529714a5d0e46f9a51e55e4cf2797cad703ab886c7c064ae290974bfbe26b874cf84b44a27c7d87cba972321f2e160f19e318689c8d4c4ca48109949292a6578609d5c535ee820349706a02d4707987e30f8f63187e943c904791e4d4f80ae13b17241adf738a087d0ff6ac9638266401000176d78045040ad90b987841e8feca1c078d338fde1e03c678002e39feafae79041fe1985cc1ed9ff95eb1e1c0d0c8c31f3c3d1cfc068293c15fd47f8168a95cae4345fefd7125308b484ba5fdf135c3a67c25a2513e3ec3e5d3e9190f970b078cf18c344e46a626524084ca4949532bc304eae29af741a4358fc37ecf0aceb0ac08fb5813e2b3aca723c202288f5895f0df478caf0014af0f9778084126b7dce2821f43fdab258e099c3540005db5f0fa82056c85ab9cf728e078d339ede3c0f110200b93f43c02840ff0cc2811e2f))))) (d 73 (bKG 0x151492170499deaefcc707c9e75c0b19e51e195f13e426e4afa9cd21536fe577e30e9c1ab0a0cd922e0c1971fb1e8a9cc4591d9f43e10c02fe77eb8e7f07de0fbc916f9f63f80af9c9965a6ef8fc31361a72e8640bfabdf53641315582e19b2a0c48534dfd18d01bcc681d168f4d3a0027ce414668704100e0255647fd907b8cf84df049e10780f49e4d21942323f4277c114ba10a70ca10224321f00751c304f04e8fdf0276fcf8ff4e8ae724462747f0932628d7f04462053990eda3d95c0f3f9b981e64f03dbcfa3f420be74926a97780b8a0a726858d9ff9b981664f03dbcfa3f420be749268b91e2bc05c48539342f26e023cfc8f188f386d8e792586410b89782ca8fc05082b8b2159a720c207ce45da39ba68fa92133a2897e49e0445c83be09728009c450d86fdc125909f4ff2c19b06027d4fd1b00b8e2cfda110a9c44cabb30b9e640a7854840cd0c88001e41c8fbc9310e04680c21c2245c408507f049b3852b0e25c2d47e3c400588d09914d208d10450fe1c9e1de392e129bfb249c8f9c302622420847e08a86707ec611622582b38970a99780dc125917d771861a605f0b7f1e1967fa22548d49aaf9ea829e5485cd7c7a41fada38ff2e2579a3c7c07f1f4fa79d064701dc5cfe0c061bc6ebf7477adcfe4c262b8ae4426aeff2e2579a3c7c07f1f4fa39c0e832380ee2e7f06030de375fba3bd6e7f261315c5722234f55723f910098891a030870889305c408507f0ee14ac38970b51fea3f6e4715799081c430c3832660d71f9374048798a143c492f25cbc879aa54acaa876d1e6144f32bf3be107a7fc6e04f8dc073dc0af63a0e6381666389cf70380e37c775f7ccf579cf72388e57ec45156fdd9ce169e20714856339149c1c4e00354b0f68f3908ce08134381a0077a880b124c8a690381a208a1fc5f0ef1c9708d9fab78e0b0c393396f0f062cf910aa8850e44d71e97852cdd36c927407a440262241f91f822a21c1fc184590960b0e25c2a65e0241) (d 72 (bKG 0x5c5412595f5dc61869817c2c0bd1e1967fa22548d49aaf9ea829e5485ea1c7a91fd1f391f78e6f9e3fa687ce3ae7f91f4d9f0bf8fe81002b643118e3fa3e71fc737cf1fd343e71d73fc8fa6cf85fc7f408015b2183774db27e9b8c30d301f85817a3cf3fc7244a91a9355f3d5053ca90bd43991f38604c44841081604543383f6308b112c159c4b8568fec8a85f4fe70d3017598580bd1c423e888a90d49aaf008e829e2a43160e3dfcfd1e64f03ec7e3368fd082f9d249aa5de02e2829c9a169377e9f91634c07acf0d93c82171c912645a4c57c0509053c990c1d3920f47523f5b3fe10aace6c18381a1a7fa3900919850518892f91728fe91995152b954874e7fbe1b6911acd90ac3b6741d6383305c2f04ceb014053bc5342476424491ad5d33ac852159c4972ee47f22013112341800a111260b8810a0fe1dc2958712e16a3f723ef24c43811a0c00508917102141fc126ce14ac38970b51fee7309abe60a755704f17027c2787b1c0ec323f89993c100873127afccf6579993d1088579888ee3f526144f4799bf3bc25e9be2e05f17039dc0dece873382ccce2e7703018de375f7bbdcee46232bec44a70f59fc68e58c74c7e582f478658ff445588a3a2773d2e15b6f7e5f878ed7870f074765e57b5ea39ae0c2cdc28291c63dbf23a325e8f66e545467101bf91e703e727cdf3c7f4c8f83e71d73fcdb3e17f1fd020056c860ddd34d01e9100988907e40b022a21c1fc184590960b0e25c2b47e022b) (d 92 JAh (d 89 (d 84 (d 82 (bKG 0xa83af87d7eb3c36c73d4788823e23d9f2fc02bc2148fc8499c3c6573fab95d53c9fc8fd1fcda5c6f30306c7c45e4ff6c48f0e37d8586a162a64f2209cf5d12bfcaf52a73f0fa7c0a8f730d3f9944e2b1fa14a28b2791da7f2788222e50f5fb8f043c8eff22f16761697178b3b0000232b123d51b2b9ad9d9010218981908874fbfe8efe43c6786970f19e000b88bd072beb9e4103f411042d7cebbfe3bf3c19b06c9ca769d3c23f6c78b95c8fc6bd819cf83e7e18a3fc8b4241e32717e5787e5782ed8171c3a1d78e65c000bc78ff9f32f79732e8102bb10e5eff17e5787e5782ed8171c3a1d78e65c000bc7ab1e3f2f79732e8103386ef5fefc38be4589c2d19d4389c005887ee0907b391fc182685c2f00e3cb2be3bf9071385a33a8389c005885e7285d9c8fe0e1342a16807789f9fbf8bf4607e8c0dac6ced5cc13c7c8c1c50be68ec0af0c5e79c920f6107673caf9f093909034bb809499898b8db89c20da895dce49e202aa486cf1f3395e68438100a5d80286448b1b62610d52576709e002a64300be523f8f7e783360d98b36bc21022ac47f395eb008042fe15bbf1e982fc19bfe6e133984d0e4733a1c84173162cc4df827858dc466745a882180c1993098ae279125dbe8efce11c120428a25c2ac2860b08ea20a24208c492ae2c85ee9cbe3bf9c134164535708d115113ce285d8000521fc2975e2b) (bKG 0xfc543d1d993d1e00bd47b276f14024030e27c8f0a7a21459624c6bca745219497b67924b408328be5f478cd0c305df13c47a0520808319f528f6f0810ae47c5f2fa3c6686182ef89e23d029020410433ea51ede205723dd43b937260ba3d7e270878f38cc6704f82ca705cd725cd722cd0e0f39c00000ef19d0761c4719cae79ce40100570c45490ef8f7e0787e3b82e4b84ecb81ef2d70cd38ccb80033e4bbf9757ccba082be21ec7f716d79fbb8ab0a2a076d5a868e96914c8c91a222021031021215434f54f80a0160f63b8419a5d1fae620b3582d0f719824d687248f4884332090442128aa4c862a673a07d1bcafc0cdff99c1334c1343ce33826698000010e498f643b1623b56a99f613880400fc720c4488cf6cff862af397060e06868fe1e8e84403414a6be65ea3fa400b454ae5721c207cc61d8d4e52ade82096a07e70f2383a9fe389b2c85ca89c30bf476474117cb158dd081929a1080392646e479c43bfea13c20c047083041865fcf8ff208d20e8e32c7883183108e8d742fa6a5fc295220ebb1e20e64cbd79306e85109110ca01ed0213efafc598fc637e7a790fc7a00989a8214a427c70fdb84c2f1feeb54e83a87bf3793886260909e6364ca4c9e4cca3e61e77a4bc34de13381e51333262621ce646545362845f0e981e7510a2128b92c16d705b4d268fd4c74c714ae9a970ae2bda0ec41f97e8f8e7c387364d591f040f8a7c00036350a31624cfc7a7c810360d48830cd1088e01f9371cddbdc4fc4b8b1b027768646a60664e0cec0000fc6dfed5ccec80815cc43b32ee2da721134b90facb0a742a1c5c89887519411da4e1b10423619081567681a44f15f899bff2b82669826879c6704cd30000021c931ec9e998e95aa67d84e201003f1c83111c57efbbd79f4b06f5616872f04e3cc85010d3d395038ba5f972c757254243387711da47ad9973186d26066db81711c9066c1a1f3c399f1cd7a240829482d20c143d1c8050419c3987e48fd7f1338fe38e3da65da3e1254fe60f6694f227c25945144fc654821ea28acfa2043713f1bfe84e58fb164dd3977417a17983ec817b227ca8cb952a44984ebe000044702f41033092121e14003bf11c6381f7a3f14828c7b2f07a3e574205228ae3c85423dcf5c58178b4b4b938c22235b1f2113493be018021908093cc43285e541c3c7f23e39f0ecc59b31f03e07c1222000f1e2c7e47a1c815040d835221bc271fc7c70c38346cc59b4e1c11012055bb95ea80297f0a9df8f121fa3bff3385e7785ed58d67598bf02fc0bf059de02008223c88f259fa633ab687a9677908421c6119f8a507c8fa3efe6e133984d0e27813c09e1e73010084e271788af563753a08f5e62b8b8888463018fc4b82e27f1ec7062686c13909d84f1c48805c1d4d9cfd0d04fa400ae7fe1ec124342e1f8071e0efe47c73e1d98b3663e07ce225078f1624f07c11e87c10124286c1a9190e6079fcf0e7c3b3166cc7c0f9c44a0f1e2c49e0f863d5abe0809214360d47c87501ff8f8e187068d98b369c384204558f672bd6010085fc2b7fe57)) (bKG 0x150f5264125a043ebf166738c6ff2798fc9ab3a12521084f8f1fb74985537dd713cfdb17a00d08803431caa078e402217c449e25c298ae3c45f9337fc9c267309a1c4f227859cc0000178bc563b5189c666f45aacf60710100ce234170e24af7ff93fe4bf17897e6f0bc0f50c4330d4bf119de0300c2b8ae31897eff748d7e33bc86218f70dd5b114a6bdf8337fc89e267309a1c4f227859cc0000178bc563b23a1c562765aacf60710100ce0751889333ce49338397eaff93fe4bf37917e4f50c4330da34481215c5718c4bfa88ee878d92248cb04c473e444798e657f8fb88ff4ffc94f22fd10f2f86e918c671b568f03c378de35889f7fb9ee259fee55b3c4f1ae0ba8f7229c1f5f8f31f93fc97cdcb62709a2c566b63a180c2b1589c4ea313b7cc8ec6231940ab7110e5fe45fa5cfff27fcee05fc2fc1ea188661aa3e2332fc0c030ae2b8c625fcbc1b1dd531bd1e332fd0c43338a2adc3af456ffc9fc9782f85e0d4040c15544197b5151812f885a90568f065f3f434fc3f32e72b2d23d6ccb3038d70c1834687cf0e67c733e99020ac5951e946895760141057621acb724c2a4f8f4f3842b304098428b0450fe1dc584750af1c87590ae57fc7a79c238204c214582287f0ee2c23a8578e43ac85329ca7d4b9609cb2760c7ba72ee5c94fb2c5eca7ca4bc32e54a91564a306369932b2f44093efa2b)) (bKG 0x41523eace2c3c2d2c08f2f02604a23568c22f0e420c665780223b03308d0bc87673c7bf9d88c62781ea86a10b49d04788781e95a0171201bd0f42e9fe7f9cca07ce27c0fa50e9e0a2baa7a847c29887741172a0837d0fa1acf72a5f5dc618698179788516b444791a934af0047416168a90b4c78f7f37303cc4f03e5e842d67491ea93bc02e28237a268553bcfe6e605989e07cbd085ace923d1721e15e0171211bd1342e9ce0b))))))) (d 88 (bKG 0x2a1e908e89ff9f1f9343391e787a39f80d05299108b0885e4d03fc0b44159a570921a160f403e97a1f3f02b817e0be84f197a389d0e0b331eb018c72393f23947b0b22c2b87743e3a2663d8ff3dfe4d0cbc20e3d3c7c3c9c3d7048094ce005845c4d3db14894495c3ba0e630b020f) (d 22 (bKG 0x5a685c49531252047efbf37d50e7c3877f3e4fce8d5ca8182bf3f50215a05757cfb7c6f2c18f060de789e99158642be6d440414408482b00e3debdf6fb1ac6319fe4fb38009e94aeccf702485613d57f5efb7c59ac6319fe4fb3800ae15d99ee03f0909fd2041f7bedf2358c637ebb93c9e7c38005010c57cf6fac85537e63ef7dbcfd6318c7eb1f937dc9e4d3e9c9325395f3dba8942e9be7defb7c8d6318c7a92ea5d2d3c9a7c29904315f3dbaa2168ff081f7bedf234b98c6fd772793cf87000a0218af9edf590ae6fcc3ef7dbcfd2e6318fd63f26fb93c9a7d39264a72be7b751285f37c7defb7c8d2e6318f525d4ba5a7934f85320862be7b75442e1ff4810542f5c83f2fd50e7c3877f3e4fb2ac89f93220609f9e51c085681954f1e3eb43edf23482cc6fd771e2129f1e84862bce17107d590b47f9f5a1f6f91a416637ebb8f1094f81211f15e70b8af28885a3fca8b5607d7ec61f8c67e7a78f05d411880f49e9c435042a28e3df7bebf231f8c6fcf71e2124f279898627ce17107d44a161577df7cbe90cf0c37f3ce6104a69893a13e78a2ba4490aa8fd9150472f4ff3ffbc3fc7813f4c47861ee427d627e41f948139e7cf97d97177230a68807a851094c89401c7fafe61ec303f1dae00793d34092cf4492cbd122e48fae42fa8e10643c64f65fe7f5c3a32e3c5a798142849fc809e931fb0f1171423f66410a1c53764f65fe7f5c3a32e3c5a798142849fca09d931fb0f11712bb320850da9f8f327b2ff3fae1d1971e2d3cc0a1424fe005098931fb0f1171423e2bc86f4dc64f65fe7f5c3a32e3c5a798142849fc00e1b31fb0f11712b15e434a5f7c3d332b223c54ba071c3060c9a5e3cc0800a2c0a156141211412d273fa3860c1934bc79820fad0ab0a0908a061229009c039516ae1c7180b1a6971ec10050be185f143f84491cfe8e1805864d2f1e6083ed16143fc1848a342400f21485575efd7f13078f1e0f079b0e7e0fa7c7c8e2633422153e9e9f20c1252e1c8071e7defafc8c7e319b4f80f71e20fe4c9626189f385c42b250b8ab9f7df2fa433c30d93f00f39841fe84927427cf146f2485947c90d7e79be9389390909590709392325f24fdc541c8084c117e75e74c0415c3ba2f651a6a6f8f7f227127212d20e12724642f927ee23b0e4042607fa9f2a020ae1d207243fdc7c4fe3f06c1f27c047689d023ba7dcc0b0d10fd9f43d81082a2920e403d21ade2f346810264e030a452920c643b143e0820914985601eca34a9747c20016234264534821b21fa23428f89f25c283de02421a53) (bKG 0xb2b808322a195f9fd46278173470e017d22610f42e084b0fe8021e84d07112980d8038f197f3f7189e079a3a7021293a08f64116a3fa402e207f28228635bc65fcfdc62781e68e9c084a4e823d13044a8fe900b8579411431ace5432bf3fa8c4f02e68e1c02fa44c21e202e0861fd0043d07a178b71e32fe7ee313c0f3474e042527411e004c14a3fa402e207d43d0c6b78cbf9fb8c4f03cd1d3810949d047801b0428fe900b856a1e86159ca8bf773389e0bcb902e2ec4d23d2b25395c043171542962f7c3d5b532202543d4b423d3afa1d))))) h (by decide +kernel)
theorem uCl6 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38:ℤ}
 (r0:bZBg x23 x12)
 (r1:bZAz x23 x12)
 (r2:bZAt x24 x12)
 (r3:bZF8 x24 x35 x23)
 (r4:bZCW x24 x12 x35 x23)
 (r5:0<=x26)
 (r6:bZGJ x26 x35 x12 x10)
 (r7:bZx x26 x35 x12 x10)
 (r8:bZBg x26 x18)
 (r9:bZAz x26 x18)
 (r10:bZJ0 x27 x23)
 (r11:bZGG x27 x23 x10 x21)
 (r12:bZBt x27 x23 x10 x21)
 (r13:bZBf x28 x10)
 (r14:bZBf x28 x27)
 (r15:bZCX x28 x10 x27)
 (r16:0<=x29+x38+x4)
 (r17:0<=x29+x20+x5)
 (r18:bZAV x29 x38 x4 x20 x5)
 (r19:bZMF x30 x33 x38)
 (r20:0<=x30+x0+4*x5)
 (r21:bZBz x30 x33 x38 x0 x5)
 (r22:bZDW x20 x31)
 (r23:0<=x25)
 (r24:bZGJ x25 x35 x12 x21)
 (r25:bZx x25 x35 x12 x21)
 (r26:bZBg x25 x13)
 (r27:bZAz x25 x13)
 (r28:bZGk x4 x5 x14)
 (r29:bZFC x4 x5 x15)
 (r30:bZNN x4 x5 x15)
 (r31:bZDj x20 x16)
 (r32:bZDj x10 x17)
 (r33:bZAf x10 x17)
 (r34:0<=x10)
 (r35:0<=x21)
 (r36:bZE2 x10 x21 x32 x36)
 (r37:bZCB x10 x21 x32 x36)
 (r38:bZAy x35 x32 x19)
 (r39:bZBM x35 x32 x19)
 (r40:0<=x23)
 (r41:bZAz x23 x35)
 (r42:bZE8 x12 x22)
 (r43:0<=x36)
 (r44:bZDk x36)
 (r45:0<=x0)
 (r46:0<=1+(-1)*x0)
 (r47:0<=x38)
 (r48:bZCa x32 x11 x0)
 (r49:bZEv x32 x11 x0)
 (r50:bZAy x3 x11 x20)
 (r51:bZBM x3 x11 x20)
 (r52:bZBM x24 x10 x4)
 (r53:bZCr x32 x19 x10 x4 x18 x3)
 (r54:bZBf x33 x28)
 (r55:bZAt x33 x28)
 (r56:bZHR x33 x5)
 (r57:bZBI x34 x29)
 (r58:bZEY x34 x30)
 (r59:0<=x19)
 (r60:0<=x20)
 (r61:bZAt x0 x31)
 (r62:0<=x5+x22)
 (r63:bZGb x19 x23 x10 x3)
 (r64:0<=x37)
 (r65:bZJv x7 x22 x10 x4)
 (r66:bZKA x7 x22 x10 x4)
 (r67:bZBn x6 x32 x19 x5 x10 x4)
 (r68:bZB3 x6 x32 x19 x5 x10 x4)
 (r69:bZB9 x9 x32 x19 x37 x10 x4)
 (r70:bZFU x9 x32 x19 x37 x10 x4)
 (r71:bZBs x7 x8)
 (r72:bZBs x8 x7)
 (r73:bZA2 x7 x8)
 (r74:bZAE x6 x9 x8)
 (r75:bZAE x9 x6 x8)
 (r76:bZAE x8 x6 x9)
 (r77:bZAt x11 x1)
 (r78:0<=x1+x11)
 (r79:bZPb x19 x4 x13 x1)
 (r80:bZJz x4 x5 x14)
 (r81:0<=(-8)*x15+x2)
 (r82:bZCV x1 x11 x19 x38 x20 x37)
 (r83:bZD5 x19 x38 x1 x11 x20 x37)
 (r84:bZD5 x20 x37 x1 x11 x19 x38)
 (r85:bZAz x20 x16)
 (r86:bZI9 x22 x34 x11 x17 x1 x5 x2)
 (r87:bZV x17)
 (r88:bZPN x11 x1 x15)
 (r89:bZFM x15)
 (r90:bZa x16)
 (r91:(0<=-2+(-1)*x15+x12\/0<=1+x15+(-1)*x12))
 (r92:bZEW x14 x15)
 (r93:bZL9 x10 x21 x32 x36)
 (r94:bZBP x25 x13)
 (r95:bZCu x17 x4)
 (r96:(0<=(-1)*x30+(-1)*x0+(-2)*x5+3*x34+x38+(-1)*x23\/0<=-1+x30+x0+2*x5+(-3)*x34+(-1)*x38+x23))
 (r97:bZNk x5 x38 x23)
 (r98:bZBC x14 x15)
 (r99:(0<=-1+(-1)*x12+(-1)*x5+(-1)*x13+(-1)*x11+(-1)*x19+x4\/0<=x12+x5+x13+x11+x19+(-1)*x4))
 (r100:bZB4 x18)
 (r101:bZCu x36 x11)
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
 exact (bk 74 uCqo (bk 87 uCqp (bk 93 uCqq (bk 57 uCqr (bk 94 uCqs (bk 98 uCqt uCqu)))))) (load r)
private def bKH:=tree85 d (fun i=>[JBY,JBZ,JBa,JBc,JBb,JBd,JBe,JBf,JBg,JBh,JBi,JBj,JBk,JBl,JBm,JBn,JBo,JBp,JBq,JBr,JBs,JBt,JBu,JBv].getD i JBY) (fun i=>[(uIE),((fun t=>jU (t%268435456) (t >>> 28))),(uA),(uW),(uS4),(uKz),(uMe),(uFA),(uWU),(uAo),(uDX),(uQc),(uCP),(uAd),(uPw),(uEz),(uU7),(uAj),(uBW),(uF7),(uEA),(uPs),(uCD),(uLd),(uCB),(uAt),(uZc),(uHx),(uC8),(uF3),(uJV),(uYX),(uJ0),(uSF),(uNg),(uKw),(uBh),(uZV),(uAe),(uAJ),(uN8),(uMK),(uA3),(uAG),(uNp),(uMA),(uZy),(uDL),(uAS),(uQl),(uQv),(uCX),(uCW),(uDS),(uDs),(uZQ),(uKr),(uI7),(uL7),(uE9),(uIe),(uB4),(uCC),(uNq),(uNE),(uQh),(uKA),(uS2),(uWX),(uKl),(uEj),(uGW),(uA5),(uC0),(uOM),(uIG),(uMb),(uSj),(uBK),(uBx),(uSO),(uEO),(uCH),(s 3 9 32),(uCJ),(uA9),(uMU),(uOa),(uY2),(uHW),(uD1),(uKh),(uSE),(ubB),(uJY),(uGv),(uCw),(uAv),(uJf),(uEh),(uZM),(uCm),(uWW),(uEB),(uDt),(uMc),(uF4),(uCG),(uBX),(uRA),(uD6),(uNH),(uAX),(uSU),(uQu),(uMg),(uOk),(uEL),(uFl),(uDO)].getD i (uIE)) (uIE) 7 5 7
theorem uCl7 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35:ℤ}
 (r0:bZBg x19 x8)
 (r1:bZAz x19 x8)
 (r2:bZAt x20 x8)
 (r3:bZF8 x20 x32 x19)
 (r4:bZCW x20 x8 x32 x19)
 (r5:0<=x22)
 (r6:bZGJ x22 x32 x8 x6)
 (r7:bZx x22 x32 x8 x6)
 (r8:bZBg x22 x14)
 (r9:bZAz x22 x14)
 (r10:bZH7 x23 x19)
 (r11:bZGF x23 x19 x6 x17)
 (r12:bZBa x23 x19 x6 x17)
 (r13:bZBf x24 x23)
 (r14:bZDH x24 x6 x23)
 (r15:0<=x25+x16+x5)
 (r16:bZAV x25 x35 x4 x16 x5)
 (r17:bZMF x26 x30 x35)
 (r18:0<=x26+x0+4*x5)
 (r19:bZBz x26 x30 x35 x0 x5)
 (r20:bZDS x15 x27)
 (r21:bZDW x16 x28)
 (r22:0<=x21)
 (r23:bZEE x21 x32 x8 x17)
 (r24:bZBg x21 x9)
 (r25:bZAz x21 x9)
 (r26:bZGk x4 x5 x10)
 (r27:bZNN x4 x5 x11)
 (r28:bZDj x16 x12)
 (r29:bZDj x6 x13)
 (r30:bZAf x6 x13)
 (r31:0<=x6)
 (r32:0<=1+x17)
 (r33:bZE2 x6 x17 x29 x33)
 (r34:bZCB x6 x17 x29 x33)
 (r35:bZAy x32 x29 x15)
 (r36:bZBM x32 x29 x15)
 (r37:0<=x19)
 (r38:bZAz x19 x32)
 (r39:bZIQ x8 x18)
 (r40:0<=x33)
 (r41:bZDk x33)
 (r42:0<=x0)
 (r43:0<=1+(-1)*x0)
 (r44:0<=x35)
 (r45:bZCa x29 x7 x0)
 (r46:bZEv x29 x7 x0)
 (r47:bZAy x3 x7 x16)
 (r48:bZBM x3 x7 x16)
 (r49:bZC3 x20 x6 x4)
 (r50:bZCr x29 x15 x6 x4 x14 x3)
 (r51:bZBf x30 x24)
 (r52:bZAt x30 x24)
 (r53:bZHR x30 x5)
 (r54:bZBI x31 x25)
 (r55:bZEY x31 x26)
 (r56:0<=x15)
 (r57:0<=x16)
 (r58:bZBf x33 x27)
 (r59:bZAt x0 x28)
 (r60:0<=3+x5+x18)
 (r61:bZEn x15 x19 x6 x3)
 (r62:0<=x34)
 (r63:bZAt x7 x1)
 (r64:0<=x1+x7)
 (r65:0<=1+(-1)*x15+x4+x9+x1)
 (r66:bZJz x4 x5 x10)
 (r67:0<=(-8)*x11+x2)
 (r68:bZCV x1 x7 x15 x35 x16 x34)
 (r69:bZAz x16 x12)
 (r70:bZMw x18 x31 x7 x13 x1 x5 x2)
 (r71:bZFM x11)
 (r72:bZV x13)
 (r73:bZNV x8 x11)
 (r74:(0<=(-1)*x8+x21+(-2)*x9+x7+(-1)*x1+x15+(-1)*x10+x11\/0<=-1+x8+(-1)*x21+2*x9+(-1)*x7+x1+(-1)*x15+x10+(-1)*x11))
 (r75:bZB4 x9)
 (r76:bZa x12)
 (r77:bZKh x7 x1 x10 x11)
 (r78:(0<=(-1)*x4+x5+3*x10+x11\/0<=-1+x4+(-1)*x5+(-3)*x10+(-1)*x11))
 (r79:(0<=2+(-1)*x19+(-1)*x32+2*x16+x29+x15+x18+x34+6*x11+x13\/0<=-3+x19+x32+(-2)*x16+(-1)*x29+(-1)*x15+(-1)*x18+(-1)*x34+(-6)*x11+(-1)*x13))
 (r80:bZIg x4 x5 x11 x10)
 (r81:bZLh x6 x13 x29)
 (r82:(0<=-6+(-1)*x32+(-1)*x15+(-3)*x19+x8+(-1)*x18+(-1)*x7+(-4)*x5+x11\/0<=5+x32+x15+3*x19+(-1)*x8+x18+x7+4*x5+(-1)*x11))
 (r83:(0<=4+x12+(-1)*x32+x18+x35+6*x11+x13+x5\/0<=-5+(-1)*x12+x32+(-1)*x18+(-1)*x35+(-6)*x11+(-1)*x13+(-1)*x5))
 (r84:(0<=4+(-1)*x8+x12+x35+x5+x18+7*x11+x13\/0<=-5+x8+(-1)*x12+(-1)*x35+(-1)*x5+(-1)*x18+(-7)*x11+(-1)*x13))
 (r85:bZNJ x8 x5 x10)
 (r86:bZBC x3 x11)
 (r87:(0<=-1+(-1)*x22+(-1)*x6+x14+x21+(-1)*x9+x29+x33\/0<=x22+x6+(-1)*x14+(-1)*x21+x9+(-1)*x29+(-1)*x33))
 (r88:bZMl x19 x8 x7 x13 x3)
 (r89:bZBP x22 x14)
 (r90:(0<=-3+(-2)*x19+(-2)*x8+(-1)*x4+(-3)*x5+2*x10+(-1)*x13+(-1)*x32+(-1)*x29+(-1)*x15+x7+x0+(-1)*x16+x11\/0<=2+2*x19+2*x8+x4+3*x5+(-2)*x10+x13+x32+x29+x15+(-1)*x7+(-1)*x0+x16+(-1)*x11))
 : False := by
 exact Gap74.uci (jYQ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35)
  (b 45 (b 22 (b 11 (b 5 (b 2 jVl8 (b 3 jVW1 (b 4 (l (q (a (a jVl jV3) jVi))) (l (o jVW2 (q (a (a jVS jV5) jVh))))))) (b 8 (b 6 jVCH (b 7 (l (q (a (a (a jVO jV5) (v 8)) (v 6)))) (l (o jVDJ (q (a (a (a jVb jV3) jVA) jVQ)))))) (b 9 jVXF (b 10 (l (q (a jVb jVAg))) (l (q (a jVKB jVGH))))))) (b 16 (b 13 (b 12 (l (q jVx6)) (l jVx7)) (b 14 jVfE (b 15 (l jVx8) (l (q jVl9))))) (b 19 (b 17 (l (o (q (a (a jV9 jVAW) jVY)) jVmA)) (b 18 (l (q (a (a jVV jVy) (m 4 jVAO)))) (l jVxl))) (b 20 (l (o (q (a (a jVs jVa) jVLL)) (q jVmB))) (b 21 (l (o jVED jVLq)) (l (o jVH2 jVC5))))))) (b 33 (b 27 (b 24 (b 23 jVCU (l (o jVDB (q (a (a (a jVHM jV3) jVA) jVg))))) (b 25 (l jVmC) (b 26 (l (q jVWs)) (l (q (a jVDL jVD6)))))) (b 30 (b 28 (l (q (a jVUs jVI9))) (b 29 (l (q (a jVc jVAP))) jVem)) (b 31 jVW5 (b 32 jVE3 jVNX)))) (b 39 (b 36 (b 34 (l (q (a (a jVen jVCI) jV4))) (b 35 (l (q (a (a jVW6 jVBu) jV0))) (l (q (a jVOY jVAe))))) (b 37 (l (q (a jVOZ jVAX))) (b 38 jVBe (l (q (a jVi jVDg)))))) (b 42 (b 40 (l jVmG) (b 41 jVCZ jVOf)) (b 43 jVA9 (b 44 jVBh jVD7)))))) (b 68 (b 56 (b 50 (b 47 (b 46 (l jVx4) (l jVx5)) (b 48 jVfG (b 49 jVNx (l (q jVmH))))) (b 53 (b 51 (l (q (a (a (a (a (a jVw jVo) (v 6)) (v 4)) jVK) (v 3)))) (b 52 (l (q (a jVa jVp))) (l (q jVet)))) (b 54 (l (q (a jVGS jVCg))) (b 55 (l (o jVDA (q (a jV1 jVv)))) (l (o jVDA (q (a jVJl jVV)))))))) (b 62 (b 59 (b 57 jVCY (b 58 jVCP (l (q (a jV0 jVm))))) (b 60 (l jVjO) (b 61 (l (q (a jVO6 jVZ))) (l jVfH)))) (b 65 (b 63 jVEx (b 64 jVXJ jVXK)) (b 66 (l (q jVx9)) (b 67 (l (q (a jVDQ jVDo))) (l (q (a jVKS (v 2))))))))) (b 79 (b 73 (b 70 (b 69 (l (o (q (a jVNw jVEo)) (q (a jVW8 jVDY)))) (l (q (a jVr jVAL)))) (b 71 (l (q (a (a (a (a (a (a (a jVBc jVAq) jVt) jVF) jVAf) jVe) jVAv) jVH))) (b 72 (l jVSk) jVCf))) (b 76 (b 74 (l (o (q (a jVIn jVJ)) (q (a jVEe jVG)))) (b 75 (l (o (q (a (a (a (a (a (a (a jVA jVW) jVAF) (v 7)) jVe) jVM) jVD) jVG)) (q (a (a (a (a (a (a (a jVCy jVx) jV6) jVF) (v 1)) jVo) jVB) jVJ)))) (l jVSZ))) (b 77 jVCd (b 78 (l (o (q (a (a (a (v 7) jVe) jVD) jVG)) (q (a (a (a jVK3 (v 1)) jVB) jVJ)))) (l (o (q (a (a jVDQ jVHd) jVG)) (q (a (a jVLD jVNm) jVJ)))))))) (b 85 (b 82 (b 80 (l (o (q (a (a (a (a (a (a (a (a jVOt jV5) jVAj) jVd) jVM) jVZ) jVAC) jVGP) jVL)) (q (a (a (a (a (a (a (a (a jVOr jV3) jVAn) jVw) jVo) jVn) jVAR) jVNz) jVk)))) (b 81 (l (o (q (a (a jVSF jVAD) jVNm)) (q (a (a jVSG jVAH) jVHd)))) (l (o (q (a (a jVQu jVk) jVw)) (q (a (a jVGJ jVL) jVd)))))) (b 83 (l (o (q (a (a (a (a (a (a (a (a jVBm jV5) jVo) jVK0) (v 8)) jVn) jVF) jVEA) jVG)) (q (a (a (a (a (a (a (a (a (k 5) jV3) jVM) jVJ8) jVA) jVZ) (v 7)) jVCg) jVJ)))) (b 84 (l (o (q (a (a (a (a (a (a (a (k 4) jVI) jV5) jVZ) jVAO) jVGP) jVL) (v 5))) (q (a (a (a (a (a (a (a jVBU jVN) jV3) jVn) jVAW) jVNz) jVk) jVE)))) (l (o (q (a (a (a (a (a (a (a (k 4) jVA) jVI) jVAO) (v 5)) jVZ) (m 7 jVG)) jVL)) (q (a (a (a (a (a (a (a jVBU (v 8)) jVN) jVAW) jVE) jVn) jVev) jVk))))))) (b 88 (b 86 (l (o (q (a (a jVCp jVE) jVAA)) (q (a (a (v 8) (v 5)) jVAG)))) (b 87 (l (o (q (a jVP jVAH)) (q (a jVLN jVAD)))) (l (o (q (a (a (a (a (a (a jVDx jVQ) jVK) jVW) jVC) jVd) jV0)) (q (a (a (a (a (a (a jVO (v 6)) jVq) jVx) (v 9)) jVw) jV4)))))) (b 89 (l (o (q (a (a (a (a jVEu jVA) jVF) jVk) jVP)) (q (a (a (a jVct (v 7)) jVL) (v 3))))) (b 90 (l jVyA) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a jVAa jVAs) jVAJ) jVY) jVEm) jVAG) jVk) jV5) jVw) jVo) (v 7)) (v 0)) jVr) jVG)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (k 2) jVAt) jVAE) (v 4)) jVFw) jVAA) jVL) jV3) jVd) jVM) jVF) jVj) jVc) jVJ)))))))))))
  (d 54 (bKH 0x47044e011f744894a4538004646bd7d161051228d0840f9c03f78a2a64a47125a35ebf11220a145180f81f001108846451b0807c0900e09) (d 72 (uA 0xa8405e) (d 21 (d 76 (uA 0x866f55) (d 73 (d 55 (bKH 0x47044e019c9af6b591e2f939e23fa83b5f49051128e08c0fa1602222282529482256240581f0a07) (d 4 (bKH 0x384d1d5b4cd63f3e17176a291e9a53a2ef8ec5a6110fe40303c3b39551f2f006737335f232560d8ef1035f60791cce3363d7c402fa4de7f46946421fc63c271be10894a63da12de6faf9014268341b03e208238bcab489424f3e9392921c984292c2eb57c4c2419c6b5d5f3cbc3c9fcfbc9dd3cd03c9cfc99c9cbce8695d0115dc98642fcb0c101de2a6bfbb328ecaaafb0904950b024b980f3bec07a47b3d833ebeca4523e59982280882b8897fd32113315730000524a370a1e4f943c06688f5cc8080ff4292007027902bedf879acd62b36797ac140a51aacabcac7a3eacbc66b08faeb25128fa7cac788023f97fd323132f5730000534b3b0b1e4f965e688f5cc8080ffc2d1c06a1f900c3babee3c39ba5f88ac5c52c21792dc789e3c0cfe204f1122f9b9ca806e1b8afb7e1e6b358adb3d7ac94a3559839b1e8fab5e335847fca051ac944a7d3e56784188cc89007c7174e012795d72e3d5fa7263c199f4cd8f22a0e960dbaff40a42f13a96a1c9a3ae485865a6cb375c54580a114241201e4c53f52ca59cb7242400814f2964e052892f894e5913fe492383614a04167991f0147032c2381e5fd6ad0897c912b526c49425f343ed17fc9390c500af679181884e27) (bKH 0x140384d45385c405030390a8a3c8d53371f002e41e3c501f25a051f232560a124361801f4950550c9492b2f848e42ca9968013f8820f21f10f5e1a077de9dfc3c8f21ca39c201888a7ca3a108c0501e26388a8d33674280a229f2bee978224a0e61530dd448a0a60f18c6a049280e522cad410c6af8808234341901e84eb2a53c9aa62672f1f2287a682b32b4121d78fa184e7fc261801cca341ec7e181861f80d4383a7bd4191830be6fc3eb2cf3f0609728c7e1655712116657098ef2096a488e102fcfa31a965b140b16a89617b13225a58fc211b185163e7b2f22e10e4e742744c3cc3e380fcf978fa0def80002b8f8399818bafb83b78808338646fb95fe7ca6532581c96845b91c847b059fbce3f88ef72588414d0986a0795209c88a832302efc793dcf1c99f7f945fa2ab2c9b24d257c6823ca34a561792ef52d79efcff6750d72a91cbd53307abb968f36a397b8a04b38e1f555edd14b969aacea211ae5df9efce89bcf1c99f083ebf26c335528da38a27d5eb0cdf5ed121999e258fce673f39c64cf0f32f90be894d39f5e30072115a42b31e88a2a0cd21852c383468562b5e0c086408c7b77a88405f8c24484849892a5d369480da891a59246da0901254d49ac1c1594d4491b5f9236d24849338400d0c89c079bd7e979cb2c336bd76349a577ef0fcf9e575fbed7b3a5d398625b8c0c5f6fa3e3f6b1fa3c422fac78f6c5a9d7e622d9585247d253544015c4e2532ca10a9406baf840834578f1b678e386dae000b8e1b67fafe208af88208d0a05207d820d0d0b9b8c8c84e4bb8b8399838bbcdcf2884c53b7de4bc7164cd92fac348d35fa7ee78ae5fbf67fcd8e93a738624f955f49dd45120522f09d45120e087820c30c79e2fa910a8978efdb26ab358fd1e4c5d9c6523c87a538f5f3ebc5d10a48f2e710894683d8fc3030c3f01a870648741e86c5c3c91ebcf43c49035744ddf00610a110980f264febf4e4e6ec4e044000a49c94607ce420dcddf0a7870c02ac99f807201990f40f2ff5fab2b270362f0444564636062e25eec1cece3f127860b822d9978072019a1000f224f))) (bKH 0xdc114441391c0470607d82cdcd6b0f3cbe002784397e4215a42053d6a913ccc2210c71213c660ae797c4106d0fa08e183f8efc3264cff8b4a8d380042d09af9ed7e9710a147430ec659667dd14d43f5bf5f4810511a0f0880f22568238985f8dfc698f67c17a9a449e45624963d1db0eea154294fc7061fc6fcd6909f10b49c2423d1f0538f5ed84c21fd1342a4ddfc77e32cb47082d341e45ecd7e1010ff2264244bcfe37e6b484f885a4e1211e93821c7af6c2627d1342949c807063c7e1f9ad61e3cbe0027a5397e4290ac1f47d6a94a463a8a7008413cb89107e02e279111aeb948308bfde28a89691c4968d7afc448828514603e07950a2d))) (d 80 JBb (d 77 (bKH 0x4011f8408c1a8408906210c86f2f8820dadefb7503b0fd55274f22b76f5f42a0dace107db5233075b2d49c3c09007218042b757cb2122befdbd607d1cfc9e4c5d9d247a564a74793d78b8aa142ae07) (d 81 JBd (d 4 (d 68 (bKH 0xe4737133d82d4806232fc17702f079e5e645e172117c87bf8f8c8f262ec63f8ca43169c5e5f965c5a31e5e39b560811773e7dddb93b2448fb872642f67d2d24737133d72d480a05193976518143c540734a8fb9234d92bb7274440a147243067c482cd68531db1a17069a0154d22caa2719a138253c4954d2fac89643765dba5a389a61708fe2cfe70b258ad0570c223c097a4f429902660512ab5f182277e910424a68604403c70e0bf8ce9e1931681f1486e010209aa2c918c4f042951f288409e134043b63c985c3f80f300f416c7e4615883d002b57a5dc1c268482a03d897134738b137ac8bcfd396acd8fcc1e45c477a322863eca8f77b62ce127623a8874c39b4ef718e1b2e0960e1a964fce82da6754c2649226cf085abf8c316e13bcb6593a6b696cdaf7142d6e0594da1b57a66fb72e4051f925d03b92324a8566c420f9b4e36840852090d8ba07898e1860c695ab092c1e32170a85ad13193822aa5cd0e16810b5770a29) (bKH 0x12d1cdc4cf4720b96adcf438403187e6b5878fb58009e94df2148560dbef61595587c2e95ef2e7ee1f3927c7cbe000e5e3d95f3e180c320c314281981ef0b3be7371f279f5f05797263f8b27f1e1e5f0f2b4eb2ff46b27f3e3e3e2b8b26fa21bdf464a59a403831a2fcb56ad382fad58204bc479a10051bd92247cc19121633e2f2fcb568c39f05e39b560811774eeedc9d92247dc39321733f17e9184fe2310c2341c08f04788d23444a31ad5106823544c748d2b01d5d1220424c68604603c2970e544737133d82d4999f7a096311450e484d1a08cbd7c901868a342603c82706107e5d85059cb24c78472c00156f55453105115c2779ca1eaaab3c0bd986f97fa6e7c7c3d0fc1813834f000032f26d6cebf0d3c40419c3877ec0e9d77ab26ea6eaa00cece9e44cc1b75e4d60bc1ce78e24f5df7df2f87c1e3ff3f81c9be120928c5e477eda31c9be52291f8d12e888e7de39f25c3664c179c38719d3040938763f4628515d8856e3bc7eb7333d3d65ef83cc1b358005f4ebe36de5389dc1b3f211a0b6f192e876df8f1fadccbf4f59b1e6758005f2e4cf3f1332f93e1f70fcfc860a71e86edba518a46568465495a22d76e52bf2148284d0984a07cbd2458be114c0c98440d1c4b0cadc24640e24524707cc023a5c82e2464bc0aeba454008480d0b89c07904760ce9ac3864cfd8b26949b7115c4d3e346bf4854850d7c58e308eb58e32cff4d05ac741e4ae4dbcd35f168a909cef7cfe833c47f021d087411d90f1f410e02012e97c443e72b9d3e821c853fa4e10a29a161180f1245)) (d 88 (d 61 (uW 0x4f4a8141894047214e5321) JBq) (d 87 (d 83 (bKH 0x2ead4747414e414603a7f94966e8e26a6d9d3219e21c699f4b805ea64e9e0824a34f89442b490aa90c6771c18bdc79a323c8e6b7f5810b59d0947884f1b6f2722610f94342d061119e0e40f66e3a78c8f239acfeb0216b3ac8f15edd3c84c20f52342d0be6f4db8f4e8e47c8f3ae7fa170a2bae7a1347c43128dbe27924c978a0e85d0ea6718ad438347414a414142450525f1c209ca488ac924b33a288632c313e78bb0000fafec820ac906192920a80f981c3b3fb7f65e47c8f81f87e4dc741f000170e3d38b069e7e57c3163d07c8106c9874112577ab4b20ea37e7d7093f50ada49658a5e8001a4dc515532f47af9e9040f219f0da4f343913c21561dc26ad280109301c0402c074892e4132c0f12051aac9a2e0711da047a55b112647b257062214490a22408d1262e7d0aa420f47f5480c9878440804040c246504a909992601046f641c66b99dd2184c20b29a386a8000e397f4fa2089ae214c5f68d8266ea25da1e49c42108c2708a1c92909a6298cac87000baa99b684a428e9aec22144fde1fdf47e55e983166c78703f8c3546a97f2feabf6b9bfafedbe1fc63aa7563fd9f22243f6689c9601008e21c8a821048174121d524851c2a84e2180622a9d608e45492390887f0b9d57c9c8e9708f0f2791cd9c5d1e0ba1759c6edb047374f3a5d1e2ba5773879079d38f7278fe1f28f978e6eb1f000bce8b19fc76f98f8c060fe4838c50b07407bd39e7f453cabe0a7853b784c794f272629c00008f53914f1e932ba70c1e3e72629d00803c74383c98a303932bf21f0fe03d07a0b121f9185697fad2a228384d0985407abf21f0fe03d07a0b121f1395621eaff38d2a228384d0a85c07ce55a38e891da9fa897a9391c0ab6d3b320a15089ff12227ba783d665921dc210802061361a0f01e37) (bKH 0x591756a3a3a0a720a301d3fd5104714114db3cc9d10e34cf95cb2741249d3c00cb469e228926d7d58869878c0b4b3f578bd51e967a8fc7e32b8c5f394043838e443d4f56103611c8e1b2715c71e1d1380157a9fc44da29f1c010dcfc081020188717fa9a1f37c6f87d1f14937a76089d3d32b451286cb148557bcc93287abd43e5f37fce705c6719c9ef08c5b10c9e7080201f1cc32bd1330c7af263c7c3e09224c3279ca028198b5779da79f5972061f270e4968fcc4ea4ef2713a184b739da79f597202236724b47e564ea4ef2713a18496fba882f8b431318003f23427a01112f0f1030c10805007bc7c51e47af43f3e5e7fe9e8a5e3e5e27e08296525c38b8fa7afa9688716b8e0c40d6a1c1a3a0a520a502567c708611d0f87f8769e5a0700497c5083963c407104c742c647dd6fcfbb9eaf49692c25a6975465c992cf18c879b9bac98a09f51b4f18586e4c9718d65348a15f8c48bf8f3e3f0c13820c0f824c7ab08104d936993029d5b1663061d0ea9c8795bf2c8bad59395e70431c50d724e327c000b0c32c8dcc9b66cb2626100826d35c838c91108c07b7541015aa89c74fef939ae28d0a149d93b5d47f9f420dd10a6539791ebe11236a8fcf88157922ac3abb12704481024ccc812624dd0923c2751a93020449f8d56e9c87353931050502e03018a8e8090205008480c004880140a582c112210ca43401048224408a458c5508914f8abb6cbf18c33568795b96cdb16c1f1eb7a878a078a0bc12048cf33cb3276c9a73e5d2d2b4a82292f24892276c0b272c849c9110ce079b7799963787ea0ffadef33cc734dcfb31e714339ce72fcb7f732b7ccdf2e53f1c97273186131f0cc34f98169c3e849c8d08c607ff063e483bf2e72651cb9e0871e3604381fcfa0de94f3e3c43b0103f211df9faf93fb3f9f9b81813f970fe85149100ba0787100eae47efcfc4f8b030b0b63f0e9600002e2e2e27effd3cbe3a5880823a988794ba5eaa5765dc31c71a51693c388e087a19ed242fbba488c47c86e38ae1841050c88007904c5d1cf8f23ecfcbe18170c1b1fac0001e3ccfbfebcfa7b10213ab10ce8f15784e00001850420825c1148e4815c410868714d2fcbe4ebc414c7e878349d144649e923105192910ac0fb237)) (bKH 0xb26ea48e26c19d35870c99fa30b49b7041189a7c421de971099af1c18308eb44238cb7cc20b2c741e10d010dbcc44047c87906101990c80f623d93c47359fc7885ace4c78855b74f213087f43d0a927308eb44238cb3fcc20b2c741e1017836f31104fc8790af4728261c18f047c678b7cad56ab1e43b1a2938e92418f1cc6ce3051b8cc65d72ba09312150fc0fac9c88209245ac330e50a2c5834e3d5800075fec4082b91097bf981d9c1fdbfbf1f1f0f43f26e1d3c00009c1c5d8c0d3cfcafc74f10103f740ee970ef04b5dfe7dae2bd00b5605a44a45e3e03de000d741413938bc07afd710178f8237a020111fb7162302fd3fbd7c7f89835ccce644f2339800002f13fa592cc62759997c84422339880408f7082819e1440f24eb892b91840e9e2d1244e26a89182007845713220bad410c3af200e582cdfe7ca71ff2f378bcd97e3a0b1f781c0e4b0085cba4bf5ce3aa7bc8a450e82c7de472393649a01431157a7a698ba60cf90fb178fe28098a1588cb3a0000b1e64f0975e62e489167440846e0e3033a2081e48499f8b4f90d708e51c23e3704e24d1ec89394fa624eec8f9a0a01389347c828a022273e4eeb90b9898cc26115258924d0c5213bd58c94c8f249af9880219f2e984a5558950830838ccb32350e3316526d8a7019128f09c384c77948bb2126342a2101e3d3ddbe6b0fd6261424e2d3c134a660f71f60fc3162c63d0080122c5041c0c2041a1001f1040383033751d0fe75d30d0b8821fca1ec78ba6cba5e820823ca295921970e1cc64b67ff98bf84f49e13e69fa849e4f466c82077b833e69f917c3cbea1414240cc19a4f4668ce7290883aa10423462e81e2c17c19b3fc7bf0ae94c2b9e10a7a0063caef0bc9fe5873a6af064e5e63cbe8484400c707095de1e137973fa10524442f81f1970e0823b424791d47448345cc1d271c901e8c8c30c9931e0db9d2401031c904e2c8b423eff15441a34d2c0c6c582c0589889008a588d022288f49f1908e22229d01aaed17c220eee3830e2518ac879e7c79fb088d197b25f4c5e09b48bec203266508231ba1b30e401cb059bfcf94e3fe5e6f179ff4163ef2f92c02172e96fd32fc38ea9ef229147a0b0f87cde5f2f93649a01466a2bede8102dfbf21fcb362dff027d972654b96f9978c75753ec8101e04387365cba66b96a0e423422501e78bf2cd8b3e4678072c8d59774cbc7365cd191ac14b962c7cd17a1aecec4389bc9ba72f33cb563ed1841e48dcbf8b45f7b97081bc24ee7cb8f2f435d7c70614f1e218cb20234c2151cc016b217d026040444531e42bd5c9c69e3e21c72e7ce9922b479898170047efc181411c14224a0899864a43ad3c53c788632c808d30854741697740581060400401a42ad1c8298531744e9ac386145b13822499b162445dd317a26c7ca140409db6031c1c6066c4003ea8c96441f9251e1704925c82324a8c48ce224fd080c34f2442fcfe22d06c133751729058288450085212252134c5319590e00175533b109043b851d35d844289eb0dcf12439d0905ce88450085213f84f71dcb1214cc1c5773a150ee147dd59a440cdf85e245104859c1606d16c10760125341db0cd71c5c410468683203e9d04c498e5d84c64e88b0f460c72a329807df5f45042bcbe38a2af47b5ab881115f51125098a089450d2a0e121f04482086a483403c709860518b1f81e0f450f03c405edeac44c64ac21c9d0940400844221c00e611783d50c8060a38e21478bf02bc7c60e1c8cc27bcfafa807243991e74e2f22774c60a463dcaf25c0c3dc5ccc390fcf4ee3c1a3463fc2b3c171773dd37165ddab7868fe3ccc2dc5e6ce55946291947f3acac3800aaedca1e439078f7b25d))))))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,⟨r6,r7⟩⟩,⟨r8,⟨r9,r10⟩⟩⟩⟩,⟨⟨⟨r11,r12⟩,⟨r13,⟨r14,r15⟩⟩⟩,⟨⟨r16,⟨r17,r18⟩⟩,⟨r19,⟨r20,r21⟩⟩⟩⟩⟩,⟨⟨⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩,⟨⟨r27,⟨r28,r29⟩⟩,⟨r30,⟨r31,r32⟩⟩⟩⟩,⟨⟨⟨r33,⟨r34,r35⟩⟩,⟨r36,⟨r37,r38⟩⟩⟩,⟨⟨r39,⟨r40,r41⟩⟩,⟨r42,⟨r43,r44⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r45,r46⟩,⟨r47,⟨r48,r49⟩⟩⟩,⟨⟨r50,⟨r51,r52⟩⟩,⟨r53,⟨r54,r55⟩⟩⟩⟩,⟨⟨⟨r56,⟨r57,r58⟩⟩,⟨r59,⟨r60,r61⟩⟩⟩,⟨⟨r62,⟨r63,r64⟩⟩,⟨r65,⟨r66,r67⟩⟩⟩⟩⟩,⟨⟨⟨⟨r68,r69⟩,⟨r70,⟨r71,r72⟩⟩⟩,⟨⟨r73,⟨r74,r75⟩⟩,⟨r76,⟨r77,r78⟩⟩⟩⟩,⟨⟨⟨r79,⟨r80,r81⟩⟩,⟨r82,⟨r83,r84⟩⟩⟩,⟨⟨r85,⟨r86,r87⟩⟩,⟨r88,⟨r89,r90⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKI:=tree85 d (fun i=>[JBw,JBx,JBy,JBz,JB0,JB1,JB2,JB3,JB4,JB5,JB6,JB7,JB8,JB9].getD i JBw) (fun i=>[(uA),(uP0),(uPm),(uIE),(uAd),(uBQ),((fun t=>jU (t%268435456) (t >>> 28))),(uJU),(uIq),(uAw),(uBA),(uFg),(uAj),(uOC),(uBh),(uP7),(uCG),(uC8),(uQW),(uAt),(uAe),(uE2),(uC6),(uFl),(uV0),(uaE),(uTK),(uQV),(uC9),(uMe),(uWJ),(uCB),(uBx),(uG7),(uL8),(uEg),(uBO),(uBi),(uJ),(uSh),(uDK),(uGE),(uHU),(uF7),(uCP),(uHM),(uB0),(uNl),(uAV),(uSi),(uJi),(uGp),(uZU),(uZM)].getD i (uA)) (uA) 7 4 6
theorem uCl8 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32:ℤ}
 (r0:bZAz x18 x8)
 (r1:bZF8 x19 x29 x18)
 (r2:bZCW x19 x8 x29 x18)
 (r3:0<=x20)
 (r4:bZGJ x20 x29 x8 x6)
 (r5:bZx x20 x29 x8 x6)
 (r6:bZBg x20 x13)
 (r7:bZAz x20 x13)
 (r8:bZH7 x21 x18)
 (r9:bZGF x21 x18 x6 x16)
 (r10:bZBa x21 x18 x6 x16)
 (r11:bZJk x22 x6)
 (r12:bZBf x22 x21)
 (r13:bZDH x22 x6 x21)
 (r14:0<=x23+x15+x5)
 (r15:bZAV x23 x32 x4 x15 x5)
 (r16:bZMF x24 x27 x32)
 (r17:0<=x24+x0+4*x5)
 (r18:bZBz x24 x27 x32 x0 x5)
 (r19:bZDW x15 x25)
 (r20:bZGk x4 x5 x9)
 (r21:bZNN x4 x5 x10)
 (r22:bZDj x15 x11)
 (r23:bZDj x6 x12)
 (r24:bZAf x6 x12)
 (r25:0<=x6)
 (r26:0<=1+x16)
 (r27:bZCB x6 x16 x26 x30)
 (r28:bZAy x29 x26 x14)
 (r29:bZBM x29 x26 x14)
 (r30:0<=x18)
 (r31:bZAz x18 x29)
 (r32:bZIQ x8 x17)
 (r33:bZDk x30)
 (r34:0<=x0)
 (r35:0<=1+(-1)*x0)
 (r36:0<=x32)
 (r37:bZEv x26 x7 x0)
 (r38:bZAy x3 x7 x15)
 (r39:bZBM x3 x7 x15)
 (r40:bZC3 x19 x6 x4)
 (r41:bZCr x26 x14 x6 x4 x13 x3)
 (r42:bZBf x27 x22)
 (r43:bZAt x27 x22)
 (r44:bZHR x27 x5)
 (r45:bZBI x28 x23)
 (r46:bZEY x28 x24)
 (r47:0<=x14)
 (r48:0<=x15)
 (r49:bZAt x0 x25)
 (r50:0<=3+x5+x17)
 (r51:bZEn x14 x18 x6 x3)
 (r52:0<=x31)
 (r53:bZAt x7 x1)
 (r54:0<=x1+x7)
 (r55:bZJz x4 x5 x9)
 (r56:0<=(-8)*x10+x2)
 (r57:bZCV x1 x7 x14 x32 x15 x31)
 (r58:bZAz x15 x11)
 (r59:bZMw x17 x28 x7 x12 x1 x5 x2)
 (r60:bZV x12)
 (r61:bZa x11)
 (r62:bZLh x6 x12 x26)
 (r63:(0<=-1+x4+(-1)*x5+(-1)*x10+(-4)*x9\/0<=(-1)*x4+x5+x10+4*x9))
 (r64:bZIg x4 x5 x10 x9)
 (r65:bZB4 x13)
 (r66:(0<=3+x11+(-1)*x29+x5+x7+4*x10+x17+x12\/0<=-4+(-1)*x11+x29+(-1)*x5+(-1)*x7+(-4)*x10+(-1)*x17+(-1)*x12))
 (r67:(0<=3+x18+(-1)*x22+x11+(-1)*x29+(-2)*x5+4*x10+x17+x7+x12+x14+x32\/0<=-4+(-1)*x18+x22+(-1)*x11+x29+2*x5+(-4)*x10+(-1)*x17+(-1)*x7+(-1)*x12+(-1)*x14+(-1)*x32))
 (r68:(0<=3+x11+(-1)*x29+4*x10+x17+x7+x12+x5+x14+x32\/0<=-4+(-1)*x11+x29+(-4)*x10+(-1)*x17+(-1)*x7+(-1)*x12+(-1)*x5+(-1)*x14+(-1)*x32))
 (r69:(0<=5+(-2)*x18+(-1)*x8+2*x11+8*x10+2*x17+2*x7+2*x12+2*x14+2*x32+(-1)*x29\/0<=-6+2*x18+x8+(-2)*x11+(-8)*x10+(-2)*x17+(-2)*x7+(-2)*x12+(-2)*x14+(-2)*x32+x29))
 (r70:bZL7 x18 x8 x0 x7 x12 x3)
 (r71:(0<=x8+x0+x7+4*x10+x12+(-1)*x18\/0<=-1+(-1)*x8+(-1)*x0+(-1)*x7+(-4)*x10+(-1)*x12+x18))
 (r72:(0<=(-1)*x6+(-1)*x4+x5+2*x9+x15+3*x10\/0<=-1+x6+x4+(-1)*x5+(-2)*x9+(-1)*x15+(-3)*x10))
 : False := by
 exact Gap74.uci (jYi x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32)
  (efAL jVWz jVW9 (l jVll) jVB1 (l (q (a (a (a jVS jVw) (v 8)) (v 6)))) (l jVlm) jVSd (l (q (a jVl jVAT))) (l jVln) jVey (l jVez) jVe0 jVMV (l jVe1) jVW0 (l jVlo) (l jVw4) (l jVlJ) (l jVw5) (l jVXA) (l (q (a jVDL jVB9))) (l (q (a jVUs jVSg))) (l (q (a jVM jVAD))) (l (q (a (v 6) jVAP))) jVeZ jVE3 jVe2 (l (q jVlp)) jVSm jVSn jVBo jVXB jVe3 jVLQ jVA9 jVBh jVDO jVSo (l jVlP) jVSe jVe4 (l jVlq) (l jVls) jVSp jVXC (l jVSq) (l jVe5) jVCJ jVCY jVMS (l (q (a jVO6 jVT))) (l jVSf) jVCl jVXJ jVXK (l (q (a jVDQ jVB0))) (l (q (a jVSh (v 2)))) (l jVlr) (l (q (a jVo jVAH))) (l (q (a jVw6 jVH))) jVDM jVES (l (o (q (a (a jVQu jVN) jVs)) (q (a (a jVGJ jVI) jVV)))) (l (o (q (a (a jVLD jVD) jVB9)) (q (a (a jVDQ jVB) jVB0)))) (l (o (q (a (a jVSF jVAA) jVFP)) (q (a (a jVSG jVAG) jVHF)))) jVKX (l (o (q (a (a (a (a (a (a (a (k 3) jVG) jVw) (v 5)) (v 7)) jVDo) jVT) jVI)) (q (a (a (a (a (a (a (a jVBE jVJ) jVd) jVE) jVF) jVD6) jVg) jVN)))) (l (o (q (a (a (a (a (a (a (a (a (a (a jVcW jVb) jVG) jVw) jVAv) jVDo) jVT) (v 7)) jVI) jVK) jV3)) (q (a (a (a (a (a (a (a (a (a (a jVcX jVO) jVJ) jVd) jVA8) jVD6) jVg) jVF) jVN) jVq) jV5)))) (l (o (q (a (a (a (a (a (a (a (a (a (k 3) jVG) jVw) jVDo) jVT) (v 7)) jVI) (v 5)) jVK) jV3)) (q (a (a (a (a (a (a (a (a (a jVBE jVJ) jVd) jVD6) jVg) jVF) jVN) jVE) jVq) jV5)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (k 5) jVAq) jVA) jVAH) jVSg) jVAz) jVAk) jVAL) jVAg) jVDg) jVw)) (q (a (a (a (a (a (a (a (a (a (a jVBm jVA0) (v 8)) jVAD) jVSh) jVAo) jVAh) jVAP) jVAi) jVFC) jVd)))) (l (o (q (a (a (a (a (a jVOH jVA) jVj) jVF) jVN) jVP)) (q (a (a (a (a (a jVn (v 8)) (v 0)) (v 7)) jVI) (v 3))))) (l (o (q (a (a (a (a (a (v 8) (v 0)) (v 7)) jVDo) jVI) jVn)) (q (a (a (a (a (a jVCp jVj) jVF) jVD6) jVN) jVZ)))) (l (o (q (a (a (a (a (a jVQ jVY) (v 5)) jV6) jVM) jVHd)) (q (a (a (a (a (a jVFH (v 4)) jVE) jVAF) jVo) jVNm)))))
  (d 45 (bKI 0xf0f900fd02200884223220e2280907c1078f040820372130fc899c60170bbe1f7280e247a47e3926d5f1240340f141a240580180e0b) (d 60 (uA 0xa24058) (d 10 (d 62 JBw (d 64 JBx (d 63 (bKI 0x1170905f9fefcbc37a856c2b0ba93903e8419097acbc85a1730f8206265c361b8d0fc3f79603c6e1059e63c20aea2043e23c03080c9852371fcfefcbc1f76b094979f9403e40899017aca49401bc63e07189980d86e48f0be3f9fac1b8849eb261725200f446168f2600d85a2a0582f1f8fcfd607884fe4c5c8c2403d230b4793006c5a540a84e0b) (d 46 JBz (d 18 (bKI 0x34143c4ccce4f4fe7c4c37931333133d3eb1f32a2f2f2b0aef4f8e7ad6ccf960a0a332a4a3ce0e9ab82231cfd1ee318c78f330fcc3c7c5cf1efe3df9084732938f02c3bdf27f1fcf9e8fa09092c9ff342b2f3711f3cfe2891e3c385928287e68a83ca1a4e91a08abf7e5fc9e13c4f13a9e9bc03ce172e7c339e9e392f8fbc373059f38b079872695c1016ef4e504090d49cf0fd61f85c2e970b9ebd3e99720c79e59a5963d863d3abd2092f01e11876af1ebf30bcc6718f1e8f4f000be7665d7e9e442d67190a94e08cc387f3f0f9cf1c79f083e9f26c334d28ba08047d5e9f46c34c9019a7f83f0fd8f0bcb362cf2f0bc2f9d80008d59b3d4db68eb7cec8203cc1a32203c4bbf9f131de4c4ccc4c7a7a9e9cc00011d4ccd3ad3bb3e9cc8100f9c8c0708f86888a04140c7a789e9d87609102ac49a2e076723bb8d898b4c53a14084d40d50fe1e2f2984c04052104484c129144e0f709e1004f00a1342e180de585d5410c1f4588a18c9922718bf2c93d1411401f3f89fd71353331e4f3c01e408e3e6bce3e7e813c8100f9c8c041490986c3772821e7a8604a4fcc2f319c63c7a3d3c002f9d9975fa79104f19c64293b9cb87e987e58b362c7af7c9d962e5c984e513263cc18f4eaf5831b403c118786f2666fd7ee0fbace542878f8b9e3dfc7bf11047ca4e3c0a0ce71f17efc5c4c3ccd4ca7b7444c27272f0ce7a78b372671fde5c301c7b1313a782017d5799f9e45e09df0274c8fd279e03c81f3e5c09c71e65d1cfd05e4102b0e0af74808a0301c9a23f73f5fab867861b4bd40b0371b8fc9774f52f9f3f78bd039e0b0732c73a381c82670441b8f4420a02309a08b222421080808a0890d0404f045fde2cd8b6c8e00e591ab0eef2f1cda667df8463052e5933e64bc0d48e3f8799c66c5c28be139e3c0e8df82c823e51f420881509de878121a2228843de3d59a78a0b24ba1303f71c2901e1fcb0ba7e63c3d8f358f9c01783d9c1edc6fe71851e8800c2132e170dc1197fa118f2f1f31fcf473f5f637fcf1010003f71300821a110bc6eaa24d) (d 13 JB7 (d 65 (bKI 0x5333913460f473d02270f41e44c479d391f26025e475647d1811047177f3e263bc98999898f4f53c98f9800023a9af5a7767c98f990201f39180ea1fae3b77e722e0ba2e0bbcbd2f32038001e45d63b6cf69df9805c840f61ae0e323381f8de1d0521350985000e838f3d020c3ec1f11338c79e00f4f2684c65e83d5d3d1a1490054ff1fcf898ef15c999898f4f53d39800023a999af587767d3990201f39180e51ea93f3c8bc13be04e991fa4f780f0000f9f2e3c32ee7ba73f41790407b874cc07af77a1e9ef97e6713d31cc9ad3e660810ce338de279ebb9de518fbe66311447b974ac072899b1146e09fb7f17966c5ae5ef00e00023560fca5ecfb4efd04e4101fe3d19701b3bc9ecfe279333135c9ef103810121a982f905e67bd39fa24722423e6268656020a4668441ba79f1bf67e23c2389f2608f3cbc23cf4130313927af04f0c5ee8fdea0999187dc5c9ac08ce77a1e13cf8bf4e13c9a9a994f13e73020227272f2f5ee7bd0cf7ce644847dc5d3580f99e09fb7f1796ad592f0bde01c00046ac38a5ecfb4efd04e4101fe3d19701bb7d3d9fc4f26a6a649e13de2070202435307105e67bd39fa24722423e626865603e6bcf3e2fdf84f261e66a653c4f79088089c9cbca97b9ef4fbd2262423ee2e9ac07ccfba40450180e25) (bKI 0x210119a31c8789a39e9cbbfae1fcf1e7c78f3f4dcf1fe000270e5c9983467eaf9e3fc8203ee839c3eb8bd487db8e23fa41c8de107083a41c20ef41ea0f99070000063836239be6f9e7ca36d1bacfe641d00803e6d051c8cd8b2377ef50442308f5a99c9aa3202bb60e9cfa92a092fea8be030520530924d3a4da03808826d0fbe9f057b2405577261e7afc7eaf3c59b16baf2cfb00011ab0be6e6d333677967d9040f9a06211990e86f144b490780fe1cf2d017c040630100a107e61378e47e04fb2cd0bf287178f985dc8d021dbc6b4fabb8c63268c9e210fdda3df4f3293a023b3915f031400162a3890b0738522fa3c2e0c028450b052371e887a8a70e6fc3f2bc1f9e9dfc1645c30c4c8bc67bcc1870e2b20b6be2010840a011480502d10c81512a5000f55d58841404a40101b484641121a0623ecc3a0a426a130a001d07268e253c0c0bc37af1763312003f300031a452e44393008701a00c29f88f3d4554bc7ab0f1c1df122b5454c3f6887878b8804747727e1fb1e78b362cf2f0bc2f9d80008d59b3dcda6651d6f9d9040f9a0d88ea5af1eac39314d62e7004454b72cc6773923e200812334170dd5fafc3c80ed49709a701f42d1350b4e3ef90201caf980ae7f18e43a0de5ff7f1387c6e2f11dd9c500833b0df66ff93a20905b2d8ec362125032e1f8dcbf8bc17781758f2f3d14117e07c85fa3bf513491fe38602e9b9c99f5f9cf0d32c7f27d04004f8e8377e826105d73c70c05d2f7286412042204511101812484314121a07a4e3d0c84848e802036908c8224340c47c11923f8570476047443791ef80dc8a06e80fe634c1b7c7ed06ed5f06d03409091981006e3d)))))))) (bKI 0x171f201f89068fc1120783a1421e7880b95c87bf44ca48c22d7da34fd6196398f610da7a29bf2204888e0ee9d104245f9fe715c570de504bb04bb1449f0860d4732c5fb0fc0820a140cc6e35f8fc56b03cdbc0859f9e3c04521971310fe4781363c7e1f84b2c078db0082cf31e00125394415f11e027cf920be3f8d34c1bacd82f5329722ab92e1fd22a049971a1f8fc56b03c42d885a46143d1ef0cb89887f24c09f1ff8fc56b03c426c42d230a1e935e2e1315e4981299c50601f8d0425f0fb940711fd63f1c936af89201a078a1f))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,r12⟩⟩,⟨⟨r13,r14⟩,⟨r15,⟨r16,r17⟩⟩⟩⟩⟩,⟨⟨⟨⟨r18,r19⟩,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩⟩,⟨⟨⟨r27,r28⟩,⟨r29,r30⟩⟩,⟨⟨r31,r32⟩,⟨r33,⟨r34,r35⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r36,r37⟩,⟨r38,r39⟩⟩,⟨⟨r40,r41⟩,⟨r42,⟨r43,r44⟩⟩⟩⟩,⟨⟨⟨r45,r46⟩,⟨r47,r48⟩⟩,⟨⟨r49,r50⟩,⟨r51,⟨r52,r53⟩⟩⟩⟩⟩,⟨⟨⟨⟨r54,r55⟩,⟨r56,r57⟩⟩,⟨⟨r58,r59⟩,⟨r60,⟨r61,r62⟩⟩⟩⟩,⟨⟨⟨r63,r64⟩,⟨r65,⟨r66,r67⟩⟩⟩,⟨⟨r68,r69⟩,⟨r70,⟨r71,r72⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem om589 {a0 a1:ℤ} :bZFM (((a0-a1)/8)):=by omega
theorem uBca {zF zH zP zPay zQ zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zm zo zpi zs zth zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:bZMf za zh zo zy)
 (r8:bZLj zth zo zg)
 (r9:(zm>=0))
 (r10:bZP0 zm zth)
 (r11:bZGL zm zi zk)
 (r13:(zy>=0))
 (r14:(zy<=1))
 (r15:(zF>=0))
 (r16:(zF<=1))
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
 (r30:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))
 (r37:bZMG zT zk zi)
 (r41:((zg>0)->(((zm+zi)-ze)<=(za+(2*zQ)))))
 (r42:(zyy>=0))
 (r44:bZGH zX zk zH za zR)
 (r46:bZHl zU zo zg zT za zR)
 (r47:bZNm zZz zo zg zyy za zR)
 (r48:bZBu zX zY)
 (r49:bZBh zU zZz zY)
 (r55:(zd<=zP))
 (r56:((zP+zd)>=0))
 (r58:bZGv zg zi zR zth zm zh zP)
 (r61:(((zR-zT)%4)=0))
 (r62:(((zR-zT)-((zR-zT)%8))<=zPay))
 (r80:bZBU zP zd zg zzd zg1 zyy)
 (r82:((zg1%2)=0))
 :0<=(((((((((0+(2*zk))+((-1)*zs))+(1*za))+(1*zd))+((-1)*(za%2)))+(7*zi))+(1*zP))+(2*zT))+(1*zPay)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 .let zdq0:ℤ:=((1+zm)/2)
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
   om30
   om5
   om54
   om51
   om44
   om33
   om28
   om15
   om16
   om137
   om160
   om138
   om205
   om170
   om139
   om107
   om67
   om35
   om115
   om116
   om73
   om151
   om144
   om131
   om132
   om66
   om39
   om165
   om2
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
   r15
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
   (om61 r37)
   (om190 r41)
   r42
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om21 r46)
   (om19 r47)
   (om68 r47)
   (om53 r48)
   (om29 r49)
   (om105 r55)
   (om94 r56)
   (om133 r58)
   (om84 r61)
   (om196 r62)
   (om106 r80)
   (om178 r80)
   (om240 r80)
   (om57 r82)
   (by clear * - no;omega)
   om6
   (by clear * -;omega)
   om8
   (by clear * -;omega)
   om287
   om410
   (by clear * -;omega)
   (by clear * -;omega)
   om697
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om93
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om360
 .let zdq0:ℤ:=((1+zm)/2)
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
   om67
   om35
   om116
   om73
   om45
   om42
   om45
   om42
   om151
   om144
   om131
   om132
   om201
   om66
   om39
   om165
   om2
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
   r15
   (om14 r16)
   r17
   (om9 r18)
   (om20 r18)
   (om4 r19)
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
   (om118 r30)
   (om104 r30)
   (om77 r30)
   (om102 r30)
   (om61 r37)
   (om145 r41)
   r42
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om53 r48)
   (om47 r48)
   (om46 r49)
   (om29 r49)
   (om105 r55)
   (om94 r56)
   (om133 r58)
   (om84 r61)
   (om196 r62)
   (om106 r80)
   (om178 r80)
   (om57 r82)
   (by clear * - no;omega)
   (by clear * -;omega)
   om6
   om74
   om360
   om287
   (by clear * -;omega)
   om589
   om135
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om410
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om559
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
 .let zdq0:ℤ:=((1+zm)/2)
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
   om151
   om144
   om131
   om132
   om201
   om66
   om39
   om165
   om2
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
   r15
   (om14 r16)
   r17
   (om9 r18)
   (om20 r18)
   (om4 r19)
   (om1 r19)
   (om91 r21)
   (om17 r22)
   (om232 r23)
   (om78 r23)
   (om12 r24)
   (om36 r25)
   (om83 r25)
   r28
   r29
   (om102 r30)
   (om61 r37)
   (om145 r41)
   r42
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om68 r47)
   (om53 r48)
   (om55 r48)
   (om47 r48)
   (om46 r49)
   (om171 r49)
   (om29 r49)
   (om105 r55)
   (om94 r56)
   (om133 r58)
   (om84 r61)
   (om196 r62)
   (om106 r80)
   (om178 r80)
   (om240 r80)
   (om57 r82)
   (by clear * - no;omega)
   om6
   (by clear * -;omega)
   om589
   om74
   (by clear * -;omega)
   om410
   om684
   om287
   om360
   (by clear * -;omega)
   om652
   (by clear * -;omega)
   (by clear * -;omega)
   om93
   om154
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
 .let zdq0:ℤ:=((1+zm)/2)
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
   om70
   om80
   om62
   om89
   om63
   om67
   om35
   om115
   om116
   om73
   om45
   om42
   om388
   om282
   om260
   (by clear * -;omega)
   om66
   om165
   om2
   om2
   om0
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
   r15
   (om14 r16)
   r17
   (om9 r18)
   (om20 r18)
   (om4 r19)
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
   (om118 r30)
   (om102 r30)
   (om112 r37)
   (om129 r41)
   r42
   (om105 r55)
   (om94 r56)
   (om283 r58)
   (om84 r61)
   (om196 r62)
   (om106 r80)
   (om57 r82)
   (by clear * - no;omega)
   om589
   om6
   (by clear * -;omega)
   (by clear * -;omega)
   om578
   om74
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om383
   om473
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om135
   (by clear * -;omega)
 .let zdq0:ℤ:=((1+zm)/2)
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
   om51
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
   om115
   om116
   om73
   om42
   om66
   om165
   om2
   om2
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
   r15
   (om14 r16)
   r17
   (om20 r18)
   (om4 r19)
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
   (om112 r37)
   (om129 r41)
   r42
   (om105 r55)
   (om94 r56)
   (om84 r61)
   (om196 r62)
   (om106 r80)
   (om57 r82)
   (by clear * - no;omega)
   om6
   om74
   om473
   (by clear * -;omega)
   om383
   om93
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
end ProximityPrize.SubmissionBinaryLower.uhf

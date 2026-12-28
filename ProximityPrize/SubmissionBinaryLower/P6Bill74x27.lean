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
private abbrev JA:=uM 0x4e08259
private abbrev JB:=uA 0xba4255
private abbrev JC:=uAF 0x489048123104805f
private abbrev JD:=uE 0xae4640415e
private abbrev JE:=uE0 0xfc6383f186980f1a3f47c744ae3c91cb6974889
private abbrev JF:=uCR 0x95e11c2f318101614bd5e45542c9e15594ba479
private abbrev JG:=jU 4233992 0x78810447d91c7
private abbrev JH:=uE0 0xfc6383f186980f1a3f47c354ae3c91cb6974889
private abbrev JI:=jU 6359700 0x3f60f1fb31383d897e8e62d2a3c034d46e950a3c3
private abbrev JJ:=d 80 JG (d 84 JA (d 4 JH JI))
private abbrev JK:=uUr 0x40f10204afb108ae53948f
private abbrev JL:=uN3 0x3f02c69968fe8f196000b70cf9077
private abbrev JM:=uUr 0x7d0b998244bb8ce573cabe8f
private abbrev JN:=uAF 0x4095c4129b009080
private abbrev JO:=uP0 0x49f0389063023f4777fd68f
private abbrev JP:=uIU 0x1c840e200980057b05013fca2bbe
private abbrev JQ:=uHW 0x8e4042404943436551
private abbrev JR:=uIF 0x86d03411c0799c272501
private abbrev JS:=uB 0x5550087
private abbrev JT:=uE3 0x7fff27e0f8e9c7abf47f73624c3124500d57e3d7a3902679c1
private abbrev JU:=uAu 0x3a72de3874e3d77d2ef80006c98f066c9a33febc8105f
private abbrev JV:=d 60 (uAo 0x1bd39f6adf86f9a4da5f7f7c6c6c5cfecd06c9918d915332d936bb6869711) (uDX (n75 ["**1^awC%PEnE3=0","5]LvQ(u,V=c0oWk","Xwy|r=2]t&U4(q>"]))
private abbrev JW:=uIG 0x8e404180404943436551
private abbrev JX:=d 7 JS (jU 3187468 0x86ca4f721212c0300161)
private abbrev JY:=uCu 0x8f60e872169c18c41
private abbrev JZ:=jU 6394510 0x72fe1f94ddfcc72c171e005b059b83b
private abbrev Ja:=d 4 (uNs 0xfa3388c27161c52763145a570c8e2ca5e51) (uNs 0xfa3388c27161c52763145a57009e2ca5e41)
private abbrev Jb:=jU 4266638 0xc7f86b778c80175591d1e12c84f
private abbrev Jc:=uKw 0xf5e3c7e66efec0f705c780534a73712427
private abbrev Jd:=jU 5317264 0x1a1f2c0fbe57cd0622dd5218c855fd141
private abbrev Je:=d 4 Jd (uMM 0xd0f9607df2be683116ea90000c855fd121)
private abbrev Jf:=s 5 8 19 0x684b20e08060216167e12121836a6421336f21
private abbrev Jg:=uBX 0x168dd1afc621c9160cd9b165e1e3264d1224764fcf9b24e45c99f9
private abbrev Jh:=uON 0x2c8dc8d7e310e78b066cd8b17878c99f446e48c9a192599
private abbrev Ji:=uF7 0x35acfc498ae5a31eb5ef36ae5d1301c48b16c55bfe1
private abbrev Jj:=uJu (n75 ["$`{A7Vs2cU*2tCr","?hXqLrn)Uo2+]eg","Y~]g}~tSE'axC["])
private abbrev Jk:=uBV 0x24fbc58cdcc69f39d09c2a89865f11f8029
private abbrev Jl:=uFk 0x17df3f8727fcf2f0f47fc774353413cb113943f31b131342001247119
private abbrev Jm:=uCR 0x95e11c2f318101614bd3e55542c9e15594ba479
private abbrev Jn:=uAc 0x2688c232650441
private abbrev Jo:=uVB 0x3055f594c04a4aee695d6ba8f
private abbrev Jp:=uF8 0x1d2efdbf2d187166fd3c1023b4e2d0e141027f1
private abbrev Jq:=uBo 0xceecf0f0d259b063974de6d0ac3f6684b656ce84021
private abbrev Jr:=uLS (n75 [",Z*@InF|b{01mM2r(m","7@Mq@[W.q[6l17&aFU","w,YX\\:ET~B_r&=>~Y"])
private abbrev Js:=uEk 0x41e110387409010040210402488a3c442b
private abbrev Jt:=uA 0xb44062
private abbrev Ju:=uAc 0x2468c232750441
private abbrev Jv:=uA 0x837d57
private abbrev Jw:=uA 0xbf4258
private abbrev Jx:=uYN 0x1c4a73b3c62204a1fd5e4
private abbrev Jy:=uO 0x834
private abbrev Jz:=uCt 0x10e228b8942013a748421
private abbrev J0:=uHS 0x1320c189111554285635
private abbrev J1:=uBg 0xf9e1e2037a70f49e41f0545d2c55dfa69
private abbrev J2:=jU 4236039 0x3d210c23273af
private abbrev J3:=uIa 0x1fb0785aa426f93a1f87a931c3f118871939f0f59
private abbrev J4:=uCu 0x2234008a11d1d40841
private abbrev J5:=uB 0x5550485
private abbrev J6:=uAz 0x80cf4825d
private abbrev J7:=uA0 0x108524010481231048461
private abbrev J8:=uA 0xb84956
private abbrev J9:=uKw 0x7e3c799c3f5998f3f8009e94e7791242b
private abbrev JAA:=uU 0x96c010481231048063
private abbrev JAB:=uO 0x836
private abbrev JAC:=jU 5278347 0xf93243c28171cf93bda3
private abbrev JAD:=uBe 0x2442049d
private abbrev JAE:=jU 4233995 0x3f3ec060909f0ef1a7f1
private abbrev JAF:=jU 4233995 0x3f3ec06090970ff1a7f1
private abbrev JAG:=uIg 0x1fe7f783361c9a5c101fb4e2d5e0c102bf1
private abbrev JAH:=uN3 0x7f9fd1e33c07acbfb0670b1d5e23f1
private abbrev JAI:=uI 0x808d7d57
private abbrev JAJ:=jU 4233991 0x1f2231067b1df
private abbrev JAK:=uAF 0x4390a59209194041
private abbrev JAL:=uIg 0x1fe7eb9b361c5a7c101fb4e2d5e0c102bf1
private abbrev JAM:=d 15 (uA8 0x7f9fae6cd8712052e0829160440f1e40421c1837f1) (d 12 JAL (jU 6331030 0x3fcfd0f61d8703cc29711621c4423c8b41a1c6215c79))
private abbrev JAN:=uPp 0xdf00018c5f8fca33dc8f
private abbrev JAO:=jU 4227599 0x7b3ce18030222c738120e3c1
private abbrev JAP:=uBb 0x10b0724088402310094be3d
private abbrev JAQ:=uL 0x36d5
private abbrev JAR:=jU 7414417 0x865c94dc7df2eb0e1708e290081040414ff81
private abbrev JAS:=uAF 0x42246cc2912c8050
private abbrev JAT:=uUq 0x3f3ec040055e2bd234fd3f1
private abbrev JAU:=uDz 0x4fb6feb9382f0b82e13f79b945d28e2424e93c10accbd87cdc9d
private abbrev JAV:=uF8 0x7f9fde0c9830eaf0407e5e7169fe20c102bf1
private abbrev JAW:=uCW 0x9f6dfd72705e1705c27ef3728ba51c4849d1b8395997b0f94ac9d
private abbrev JAX:=d 17 (uUq 0xdf0001007f8fca32ebcc8f) (jU 3181200 0xe287c001401d8f0b079f158723)
private abbrev JAY:=jU 6331029 0x9dfdb2609880d634445811c474d46884e9f129f41a67f
private abbrev JAZ:=jU 4233998 0x1e48f8000c119cc10ff1a7f1
private abbrev bL:=s 4 9 12 0x22a00843d82940a4400aa050240
private abbrev bM:=uCs 0x812027804123202c214725334e31
private abbrev bN:=jU 7377436 0x9f8f43d3935c5c0f3c3c27bc03d700b6a3ea03d07885193c04dc23eaac85
private abbrev bO:=uPs 0x6f38210cd0671431fe711f
private abbrev bP:=uF3 0x1f9d1fb1e70cf01f9f4fcd5d0792391ddf674889
private abbrev aq:=uA 0xb44061
private abbrev aF:=jU 4233991 0x1e604107fa1cf
private abbrev aj:=uM 0x4f4825c
private abbrev ao:=uAc 0x2548b232710441
private abbrev aG:=jU 4231947 0x29f3e04c24530ee69b9
private abbrev aH:=uYW 0x5cf9f04c24a6133a788f9f99e9
private abbrev av:=jU 4233991 0x1e604107f99d7
private abbrev aw:=d 95 (d 4 ao (uYW 0x5cf9f04c249e173a788f9f99e9)) (jU 4231947 0x29f3e04c244f0fe69b9)
private abbrev aI:=jU 6357517 0x3f0161931607fc3cc107da2c28f
private abbrev aJ:=uU 0x91914c04020110844c
private abbrev aK:=jU 6390290 0xe87e2c7c0c6df0f8320101f1974e86b05020ae1
private abbrev aL:=d 15 aI (uC4 0x3f8a1d390987befcc936203ec07500862fb028c9abf1)
private abbrev aM:=jU 6359566 0x7e16c9c5c7fd1e70301317170b1f
private abbrev aN:=uO2 (n75 ["D&7]V9x?<Oq5p;ih$","R,pJ?uqGkQqzQ#;1h",";S%s5ats.5]zO$.9:"])
private abbrev ap:=uA 0x847e56
private abbrev bQ:=uCy 0x64df5f8b31f8c66d3e03d3cf105f59484992909f385c6e1
private abbrev bS:=uGv 0x7320fcbf47c73e1c3b33f207c9f648af2e284a41267e79524802791
private abbrev bT:=uAe 0x3ebf8798fc637e3d1e9e42fa12a6d38f3f38023dc0922b
private abbrev aO:=uJb 0x3f9b99c4f03cd8b3f0fe3f9c652552b2539de8655
private abbrev aP:=uHl 0x3a7f3b09626c7253c202e4b0483cf4083702e0df9
private abbrev bU:=jU 6394512 0x1d3f9fcc4d8e5a78407d89f2d2c0b840af9
private abbrev aQ:=jU 6328982 0x1f3f9d921c98707b4f20bc872447a2e19b85c8563d
private abbrev bV:=uHi 0x7cde8f192e30c33c70cf47ce610b9638e98e6bcf14215f1
private abbrev bW:=uCy 0x1f5f8b31f8c66d3e03dc7882f9c6524a4c9484f9c2e3725
private abbrev aR:=uGv 0x83f2fd1f1cf870eccfc81f3cc915e3c38a12720933f3ca924013c99
private abbrev aS:=uFY 0x271c603c69a5c78c82171c868433e0287f
private abbrev aT:=uDM 0x6279dc6078d34f96829715e1f33b96205228aeb9
private abbrev aU:=uJc 0x8e607989e978130917c8f9389a73312201352579
private abbrev aV:=jU 6328982 0x1f3f9d921c98707b43a20bc87847a3e119c05c6e3d
private abbrev aW:=jU 6328983 0x1f3f9d921c98707b43a20bc87847a2e199c05c8563d
private abbrev aX:=uFY 0x271c603c69a5c78881005d068433c0287f
private abbrev JBA:=uXG (n75 ["(ea6(g6{ktr/ia@A8","IuTvLidjnRQhRO5}#","]ZbxVbf[aU*>#Sy}c"])
private abbrev JBB:=uFk 0x7fc31579cb830703434ff4742201a0a535f32f51fd2005a2a572b9
private abbrev JBC:=uE0 0x11c603c69a5c78881005d164733c02848857
private abbrev JBD:=uAF 0x4cd0482629048062
private abbrev JBE:=uCM 0x5044859245ca9632
private abbrev JBF:=s 6 8 11 0x88408180a7418043846381
private abbrev JBG:=uE 0x8a6b424865
private abbrev JBH:=uDL 0x1a7a2f97d1633430c177c4f9a0410808a09f56dbc4
private abbrev JBI:=jU 5347983 0x3f1fc1a325c70e9cb92e99b28fce2fd9af
private abbrev JBJ:=uB 0x56d0087
private abbrev JBK:=uGJ 0xf4f7f8f0b4b38bef178178b3b0000232b1b571b53435b3b20203f34
private abbrev JBL:=d 18 (uIo 0x74f7f1c29d0a6fe0915282e29d00016891d63d4a15a7481067) (uF6 0x1d2df87e9ef0d31c751c698bb0cf25c2b00c7d9e6ecaca8134b)
private abbrev JBM:=uA8 0x7d5f2d19e70bc9705daf05daf48811da71e9c78b2ba00af
private abbrev JBN:=uDt 0x1fa6e30c34c07e16fe3cf3fc7244a91a9355f3d5053ca9
private abbrev JBO:=uGE 0x73d71605e2d2d2e5e2c2cac08096d05a4ef676460020025f
private abbrev JBP:=uA9 0x1bf32f33edf0bc3f3cbaf09e7f974e7c3931e6e78ff0c18bfaf2fefc7fa64cacdd
private abbrev JBQ:=d 4 (uGQ 0xbe8eff9f84ce6134b89e267301008865311dea466a345acce642210fc6411) (uIw 0x791dfe7c2cec2d2e2f167600004656247ae36a686b67640403f34)
private abbrev JBR:=jU 6357641 0x3e2c57e15e001504cc0f
private abbrev JBS:=uGk 0x7a303c4cc7eae189d317c1793486729b5
private abbrev JBT:=uQZ 0x73d71605e2d2d2e5e208848096d05a4ef004a60020025f
private abbrev JBU:=uDU (n75 ["c]dubo'P/n@7(uM","(0Ifib93(+R4K6?","Fi+:WRj5<rR$d"])
private abbrev JBV:=jU 9542174 (n75 ["'ZZW&6+MyQpbsLu$g","(Xt*SJpJCKCuYfX`O","kc:<Q(s^^.;;{5>"])
private abbrev JBW:=uG8 0x187f7bcf94f263e6261efd3d4f263e600008ea64ce6d64e3dde398f9a0201f3a19
private abbrev JBX:=jU 9574933 0xff9f1f9343391efa39f80d05299108b0885e4d03fc0b44159a57
private abbrev JBY:=uAz 0x83411cc5b
private abbrev JBZ:=jU 4233991 0x83c0843a1bf
private abbrev bX:=uA 0xb24057
private abbrev aB:=uM 0x435cc5b
private abbrev bY:=d 80 aB (uYa 0x1eee807008c28727b414a2608d6573ebe4)
private abbrev aY:=uE 0xa74641415e
private abbrev bZ:=uY2 0x59e62989675d52168380f1af5f881
private abbrev b_:=uRJ 0xc1482400811084210d85102d0b558260e009058712c41b46dc
private abbrev c9:=uM5 0x3028581c068340a3216841480b01e84183d202210a10483101
private abbrev cg:=jU 6363662 0xc1f8cb2cc7dd14d865bf5f481
private abbrev ch:=uN3 0xf62c3f196598fb8002bc1cbf8877
private abbrev ci:=uMJ 0x3e3c3cbcd6b0f3cbe002fe5f908579
private abbrev aZ:=uVO 0x160fc3162c63d0107da2820e
private abbrev cj:=uJV 0x846a908c4a3f9d6561c92aedca1e449
private abbrev cm:=uIe 0xc23ad108e32cff3082cb1d07927836f31104fc899
private abbrev cq:=uQU 0x1833a6b0e1933f4616936e22b89a7c421de90a9
private abbrev cs:=d 12 (uAd 0x311ec9e239acfe3c42d67263d175b74f213087f44d) (jU 6357400 0xc23ad108e32df3082cb1d0791f010dbcc44047c899)
private abbrev cv:=uZS 0x2c7e6b5878fb5800ae1be43b
private abbrev a_:=uCc 0x8ca152158e19a1
private abbrev cw:=d 19 aZ (uN3 0x471a1f8cb28021f010051ae2077)
private abbrev cx:=uNg 0xe9ddbca87d55400ceb72233
private abbrev cy:=jU 4233992 0x797d88843a1bf
private abbrev cB:=uB 0x5410485
private abbrev cF:=uSG 0x127b3b81c040628210413c114215c217c41
private abbrev aC:=uP 0x5c4a810b8
private abbrev b7:=uM 0x421c255
private abbrev cH:=jU 5311118 0x1f3e3a15311e8b47e042d5683c
private abbrev b9:=uIE 0x8110044211190c7314
private abbrev cI:=jU 6363661 0x1fa1632c731ec21b5f0df9106f
private abbrev cJ:=uA 0x826653
private abbrev cK:=uPz 0x1f50882231e50401c0c241bf2ce2
private abbrev cL:=uEg 0x8741404a40707b4846421318
private abbrev cM:=uB6 0x1c0bb160e9eb86cc491a
private abbrev cN:=uAU 0xc020a761606a766661a2a960
private abbrev cO:=jU 7475614 (n75 ["hgEnjDPB@e5/C{","BDiz&zS[B3j#wf","oU'b:c|&4/EWDx"])
private abbrev ba:=uCU 0x7e0469acc043c78400b886fd04c37
private abbrev cP:=uAk 0x8b424242407211202a4c7014222a
private abbrev cQ:=uBb 0x8f018121856442488e2620
private theorem bk {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false)->False) (r:known c (follow g i true)->False) (h:known c g):False:=
 (choose h i).elim l r
private def uABX:RArray Formula:=(b 52 (b 26 (b 13 (b 6 (b 3 yP6 (b 4 (l (q (a (a jVp x8P) jVR))) (b 5 (l (o yDV (q (a (a jVf JfY) jVU)))) Jk3))) (b 9 (b 7 (l (q (a (a (a jVV JfY) jVI) jVB))) (b 8 (l (o Jjf (q (a (a (a jVs x8P) jVN) jVD)))) (l (q (a JnX Jgo))))) (b 11 (b 10 (l (q (a jVX Jn0))) (l (q V3l))) (b 12 (l (o (q (a jVm Jo1)) (q V3m))) (l (q yFw)))))) (b 19 (b 16 (b 14 yBf (b 15 (l yP7) (l (q (a (a jVd x8Q) (v 4)))))) (b 17 (l (q yP8)) (b 18 (l (o (q (a (a jVw JfW) jVY)) yP9)) (l (q (a (a jVa jV5) (m 4 x8Q))))))) (b 22 (b 20 (l (q yPa)) (b 21 (l (o (q (a yMQ yxi)) yPb)) Jhp)) (b 24 (b 23 (l (q (a (a (a jVv JfY) jVI) jVW))) (l (o JhN (q (a (a (a jV9 x8P) jVN) jVx))))) (b 25 yz6 (l yPc)))))) (b 39 (b 32 (b 29 (b 27 (l yPd) (b 28 (l yPe) (l (q yEa)))) (b 30 yLd (b 31 yLe yL3))) (b 35 (b 33 Jia (b 34 (l (q (a (a yFx JhJ) JfV))) (l (q (a (a (a jVD jVx) JhV) xed))))) (b 37 (b 36 (l (q (a (a x8P jV1) JgB))) (l (q (a JRS Jgu)))) (b 38 Jh8 (l yOJ))))) (b 45 (b 42 (b 40 yPf (b 41 Jkk yyY)) (b 43 JgS (b 44 Jh6 Jk9))) (b 48 (b 46 (l (q (a (a jVt xhL) jVj))) (b 47 (l (q (a (a jV1 xnV) (v 0)))) (l (q yPg)))) (b 50 (b 49 (l yPh) (l (o (q (a (a x8P jVR) jVN)) (q (a (a (a x8P jVR) jVD) JgZ))))) (b 51 (l yPi) (l (q (a (a (a (a (a jV1 jVi) jVB) (v 4)) jVZ) (v 3)))))))))) (b 78 (b 65 (b 58 (b 55 (b 53 (l (q (a jV3 jVz))) (b 54 (l (q (a jV5 jVu))) (l (q (a yw8 Jin))))) (b 56 (l (o JjV (q (a jV4 jVd)))) (b 57 (l (o JjV (q (a JQ4 jVa)))) Jh9))) (b 61 (b 59 Jhn (b 60 (l yPj) (l (o JkY (q (a (a jVR jVB) Jgt)))))) (b 63 (b 62 Jnt (l (q V3n))) (b 64 (l (q V3o)) (l (q (a (a (a (a (a (v 6) jV1) JgB) jVE) jVB) JgP))))))) (b 71 (b 68 (b 66 (l (q (a (a (a (a (a (v 9) jV1) jVi) Jap) jVB) (v 4)))) (b 67 (l (q (a (a (a (a (a jVC jVt) jVh) xmJ) jVD) jVY))) yL5)) (b 69 yL6 (b 70 yL7 yL8))) (b 74 (b 72 (l (q yPk)) (b 73 (l yPl) (l yPm))) (b 76 (b 75 (l (o (q (a (a JQ7 JgB) Jka)) (q (a (a JQ7 JgF) JnQ)))) (l (o (q (a (a (a Jgu JhD) jVe) jVG)) (q (a (a (a jVh x8Q) jVl) Jap))))) (b 77 (l (o (q (a (a (a JgW Jj4) jVe) jVG)) (q (a (a (a jVS xmJ) jVi) JfW)))) (l (q yEb))))))) (b 91 (b 84 (b 81 (b 79 (l (q (a (a (a (a (a (a yE2 jV0) jVJ) Jgl) jVe) JgC) jVH))) (b 80 Jpu (l (o (q (a (a (a (a (a (a jVD jVt) jVC) jVh) xmJ) jVY) jVM)) (q (a (a (a (a (a (a JkX jV1) (v 9)) jVi) Jap) (v 4)) jVo)))))) (b 82 JhY (b 83 (l (o (q (a (a (a (a (a (a jV2 JgJ) jVI) jVm) jVB) jVx) jVg)) (q (a (a (a (a (a Jgy jVN) jVX) jVD) jVW) jVT)))) (l yFs)))) (b 87 (b 85 yPn (b 86 (l (o (q (a (a (a (a (a (a jVN jVs) x8P) jVD) jVq) jVM) jVr)) (q (a (a (a (a (a (a Jn6 jVV) JfY) jVB) jVK) jVo) jVc)))) (l (o (q (a (a (a (a (a (a (a (a (a Jnc JnQ) jVF) jVY) Jge) Jg2) jVl) jVr) jVJ) (v 1))) (q (a (a (a (a (a (a (a (a (a jVT Jj4) (v 7)) (v 4)) Jg9) Jg5) jVS) jVc) jVG) jVe)))))) (b 89 (b 88 (l (o (q (a (a Jnc jVx) jVt)) (q (a (a jVT jVW) jV1)))) (l (o (q (a (a (a (a (a Jl0 jVE) jVl) jVg) jVo) x8Q)) (q (a (a (a (a (a jVI (v 5)) jVS) jVT) jVM) JfW))))) (b 90 (l (o (q (a (a (a (a (a (a (a (a JnO Jgl) JhV) xed) jVJ) (v 5)) jVe) jVM) jV0)) (q (a (a (a (a (a (a (a (a jVW Jgs) JhJ) JfV) jVG) jVE) (v 1)) jVo) jV4)))) (l (o (q (a (a (a (a (a Jn6 jVg) jV1) jVi) jVP) jVE)) (q (a (a (a (a (a jVN jVT) jVt) jVh) (v 3)) (v 5))))))))) (b 97 (b 94 (b 92 (l (o (q (a (a (a (a (a (a (a jV2 Joe) jVN) Jkb) jVb) (v 7)) jVB) JgP)) (q (a (a (a (a (a (a JRq jVI) Jin) jVO) jVF) jVD) JgZ)))) (b 93 (l (o (q (a (a (a (a (a Jnc jVJ) jVl) JgC) jVb) Jge)) (q (a (a (a (a (a jVT jVG) jVS) JgG) jVO) Jg9)))) (l (o (q (a (a (a (a (a (a (a (a (a (v 5) (v 7)) jVB) JgP) JiQ) JgW) jVr) jVG) jVT) xmJ)) (q (a (a (a (a (a (a (a (a (a Jk6 jVF) jVD) JgZ) JiY) JgF) jVc) jVJ) jVg) Jap)))))) (b 95 (l yD9) (b 96 (l (o (q (a (a (a (a yxa jVi) jVU) jVJ) (v 4))) (q (a (a (a (a x8P jVh) jVR) jVG) jVY)))) (l (o (q (a (a (a (a (a (a (a (a Jlo JfX) jV9) x8P) jVB) JhJ) JgB) Jka) jVJ)) (q (a (a (a (a (a (a (a (a jVR Jck) jVv) JfY) jVD) JhV) Jgu) JhD) jVG))))))) (b 100 (b 98 (l (o (q (a (a (a (a (a (a (a (a (a (a (a Jlo JfX) jVS) jVc) jVg) jVG) jVP) jVY) jVO) jVF) jVq) Jg2)) (q (a (a (a (a (a (a (a (a (a (a (a jVR Jck) jVl) jVr) jVT) jVJ) (v 3)) (v 4)) jVb) (v 7)) jVK) Jg5)))) (b 99 (l (o (q (a (a (a (a (a (a (a (a (a yJv jVI) jVb) (v 0)) jVS) (v 7)) jVq) jVr) Jka) jVR)) (q (a (a (a (a (a (a (a (a (a JfY jVN) jVO) jVj) jVl) jVF) jVK) jVc) JhD) jVU)))) (l (o (q (a (a (a (a (a (a (a (a yJv jVB) JgH) JiV) JgC) Jgm) Jge) jVR) Jg5)) (q (a (a (a (a (a (a (a (a JfY jVD) JgT) Jk7) JgG) Jgb) Jg9) jVU) Jg2)))))) (b 102 (b 101 (l (o (q (a (a (a (a jVI jVY) (v 5)) jVK) jVM)) (q (a (a (a (a Jl0 (v 4)) jVE) jVq) jVo)))) (l (o (q (a yJc jVr)) (q (a yJb jVc))))) (b 103 (l (o (q (a (a (a (a (v 4) jVi) Jlu) (v 1)) JfW)) (q (a (a (a (a JYA jVh) JjI) jVe) x8Q)))) yPo)))))))
private theorem be {c:Context} (h:known c (follow uABX.get 55 false)):False:=
 Gap74.udp (d 79 (uA 0xaf405e) (d 80 (jU 4233992 0x78810447d99bf) (d 76 (d 84 JA (d 83 JB (d 81 JC (d 4 (d 86 (uYL 0x12f43a00411771e1443f554ddcd5) (d 87 JD (d 74 (d 23 JE JF) (uSD 0x137a2e83ca045ef0d1609cac6465fa9)))) (d 23 (uE1 0x3f18e0fc61a603c68fd1f1d12b8f000dcb6974879) (uCj 0xfc6383f186980f1a3f47c744ae3c8998ada5f14089)))))) (d 87 JD (d 84 JA (d 81 (uU 0x80a81048123104845d) (d 83 JB (d 4 (d 23 JE (d 74 JF (uCS 0x2578470bcc288101614bd5e45542c9e15594ba479))) (d 23 (jU 7473812 0x7f38371fce38973c712fe8b83712657c81e635d29187a403) (uSR 0x27c460f8052038a3eaf415c711184d4b9247029)))))))))) h (by decide +kernel)
private theorem bf {c:Context} (h:known c (follow (follow uABX.get 55 true) 79 false)):False:=
 Gap74.udp (uA 0xaf405e) h (by decide +kernel)
private theorem bj {c:Context} (h:known c (follow (follow (follow uABX.get 55 true) 79 true) 83 false)):False:=
 Gap74.udp JB h (by decide +kernel)
private def ab:=tree85 d (fun i=>[JC,JJ,JA,JK,JL,JM,JN,JO,JP,JQ,JR,JS,JT,JU,JV,JW,JX,JY,JD,JZ,Ja,Jb,JH,JI,Jc,Je].getD i JC) (fun i=>[((fun t=>jU (t%268435456) (t >>> 28))),(uFc),(uDS),(uQM),(uU9),(uBz),(uHr),(uH7),(uEZ),(uKw),(uHi),(uP8),(uY4),(uDq),(uMg),(uGE),(uV5),(uXK),(uMk),(uH5),(uE1),(uCG),(uBX),(uES),(uGH),(uBq),(uOX),(uET),(uQ3),(uEU),(uS5),(uKH),(uBx),(uHU),(uaF),(uEO),(uCr),(uFB),(uK),(uQv),(uFo),(uG1),(uAo),(uA4),(uJa),(uEj),(uDn),(uDT),(s 5 11 20),(uHy),(uSy),(uRI),(uAC),(uWX),(uPN),(uG2),(uAP),(uVG),(uCi),(uBV),(uCP),(uR9),(uDC),(uQ2),(s 4 6 21),(uJT),(s 4 10 19),(uOF),(uAu),(uD1),(uVY),(uDX),(uGp),(uMY),(uD5),(uYj),(uDL),(uOc),(uW),(uSQ),(uGm),(uGT),(uCH),(uU2),(uOC),(uMb),(uJU),(uNm),(uQX),(uJz),(uOj),(s 5 7 13),(uTG),(uaA),(s 3 10 32),(uSh),(uDF),(uS9),(uLl),(uCc),(uBB),(uH6),(uC6),(uRW),(uMc),(uBA),(uAZ),(uHW),(uWW),(uEY),(uAG),(uDa),(uRP),(uIo),(uK0),(uCo),(uGD),(uOf),(uLJ),(uAx),(uT3),(uCY),(uB4),(uVt),(uWU),(uC5),(uA5),(uBs),(uCC),(uD3),(uXw),(uLm),(uDY),(uLX),(uC8),(uFz),(uCX),(uBo),(uDt),(uF4),(uJk),(uFX),(uCA),(uEb),(uHg),(uJo),(uD2),(uLK),(uMM),(uQz),(uIp),(uEk),(uDp),(uVd),(uZe)].getD i ((fun t=>jU (t%268435456) (t >>> 28)))) ((fun t=>jU (t%268435456) (t >>> 28))) 7 5 8
private theorem bl {c:Context} (h:known c (follow (follow (follow (follow uABX.get 55 true) 79 true) 83 true) 23 false)):False:=
 Gap74.udp (d 67 (d 81 JC (d 56 JJ (d 86 (ab (n75 ["(A.#5I@K#@?_?\\fOd]6h","~;mvb_PyzV(f#mVFaZ=g",".AMZ;D9ZX*n0UYr]c9^o","+^jM`TTI>Hnb}+GE\\pPn","a:jvK~B<C}kdbDkSNu=<",";8$vA:N^G4'g%(q%nQ%*","p8>jj|5^mh#MdZ1$YPUf","}EEY4l9/kOl)mc(J_|wO","*M+J.kcR6]{qIctWl}dh","5@/Ph6$yUL^1QXy&bzf%","CaObO$W)h{VkY~Q3Q)f/","`ZBurA6^6Gr*2B2a:ZK_","nF//7rjv0L*sdK\\L{&mY","\\oz0ECqGC;m69QGMxLXB","sAQJv;W[w@i@p4z[Y_0k","oP0+Qu2Klbrt[G'Aq^/`","X1vVAsfq1VMwEz_<HA`&","tT$iZ'~v9SrAxthisU^6","I[9#Og2G~m5:U;}BiH$i","Nu_LuI,o81r::M|6{LV|","@4`Nn@K2{3}MlEPeG>jT","G=_z/*,wl;&1z8`~Oh3;",".,5>aTeXIE.oJw~7GE{>","@8sF:owhFdbLclJ\\Dxa@","'NW>Uu8^S`[r>`KgE2Ja","+~rAsMdDW3Hr3<S+z1Ny","J,b=rOOef5ZMW*_p^w4'","v|cw{W[hJpSE6Qq<a+VM","Rwu=>D2]q?TK<RK=1W7i","h?yn@Q%x7S1U`@wM,*9;","WT')yP_:Y]#*VR^@[lZY","%=f%7vrAO|j{)q?`Ir]6","y&{2uN6sBX#MNVdoiY5B","]8A)&%w4M2UX|B(O]uXb","D/?.:V(GFcBF8u;O[21}","6zSqP7/1w(_i.R@tFuM%","C.Z^x$Vf@,_iBH;@^H~U","8}'iHY_A3KN^E\\3ruGO4","8`ZT#%y*B"])) (d 75 (d 82 JN (d 49 (ab (n75 ["%B=ZD^bB;Z\\I}nLr?L)H","MVaWz{`|xLn+A4KXIb,$","whF?zP&UqxmG&R3?vdSv","r6D&fBSu[U]aqX=)HANF","\\^3]NM5}joF2FGO,(,A9","4DJhn&`70yL_M0=w17TV","oB+QL5/ti/74XNfEo>=^","%Og[MVlUQMVKo\\B<.,IO","%>}A^6OE}.lX|S^f{#z>","'V31Z>WUd1L2M)VBd^<p",":Y_DaBJ*0jtY{)]9@#t/","rLn]5WrY'V_HDyiH5_i~","3^Q}q(_?q,z3Kr~=4L(Q","msW]v_=FAc:p7:2)YgT6","^BSWAs_t8P'D7u~4s.sg","2WEzP6?Sxp8M%;3^=Dhr","?mqBW%FGXvAC(_d~kg~1","8s&>~lrZUrocb{lbRw)/",":b%PcKcj}IrxL#OCYYDi","(9b<A@4xBnR*I$Z)&$u5","N8fyjG^mI;_perWCiMBZ","G58,LkRW\\djc|Ki2$&/T","c)v\\#x/2lINAFK^*9o0Q","kF:A'upiUSc0PR6/u@(_","aVpG$}#CD/vNR}2llCAE",")enCct34_zBWR4|>2xt7","Tam/%p~a4]#_'e%^X(E8","dWm[}p_DHN8SQaGxbGV]","P@?qN%x4SouQ*64Qk^IB","4{Lys[k;.n(8tB54)cjg","t+1K@*\\k7XM3=Mau/y$l","Pl>]c\\7=6xvmLQBGYvN2","n4N#.O+k&=t@Ec{\\Vg'O","/mfZq"])) (d 4 (ab (n75 ["/HcRLel8=IR&(GspU`k","=O{UD(Bcwr.[$+d)cvc","gRQ>QukYLW.|@exYjnS","62PEZs}@y~H0fm&GSD<","?fqX*E]Cb;ic+3+^?u$","f@}%j4Xw.R}RZ+iFE`o","=y]MEL2gC6gUJ@ytlns","8sE}NNVbu,ufENy=ye_","R93p,VWz.n&bx5}[`Oz",".ouR8dtrM\\LyJ`lM5A&","nqnWN~+kek^51:i}|hK","UZ]l\\M3Fd#.c7Vrj=&O","hPs=I;b\\v],GQdW"])) (d 20 (ab (n75 ["$YiP_\\f:iEGZR?LkIy':","?Fq;lp*Z4.xLP]_qG)W<","~d+AC@r;8R@q.)RN|d3u","AVyU=BTKgs7xUeb;c^:^","_~O7{r<<K%tpM>@rHrqi","MJihnw|(UED#S\\j:r996","qpV'$2~~30ysxwdV=Yz(","[>8rZvP8(;DFBSlGkqh3","7=z`?bzkm0BX2mhesFiO","0q*.Cg'#gYVn@oU+)bT}","8<UXOvoF@bB^NX`B>e}E",",h/nhm.z752)`xuFAmQ+","$)#Ad\\%1$h#qK/vzpn#s","fo8+WKf/DXvI{gAYewkO","OX.@*U8=EQ(\\qeJzAkM%","4?S8\\%A::Fy_s2D>s:<f","?deuT~d2@k4YWMf~{FTK","T]Gu+:A)'r7<%yvOM:t4","48&:$8i2(Vr2('31rE*m","Uu*@9:lig+6_`KBya#|/","QPnUgjs{Es0n*jGd\\j&z","*;vZolguF1a]F0q==xWK","82ew\\E]K]q;l.r4&_)_T","<|+0,6c\\s^%EgT@I[}x3","Njcm8.(ibZ$_14>A}AD<","b'PXts9oLL/[9QL6}BqE","q.?]g+Ns`sG)'*]f'@7'","}z*]'fRoV.~@^$5S;C~Q",".4Pqf?7uJmgRa'Rf\\$VV","F,wGhr:zpZIRvLV#2C(`","J;}v=WKREHDTO=,OV*m8","'DF?RJh#=3t&Lw'y3I1A","v1uThi2(Wl7PPHEy>qq2","uC8yT5MhLtGunKA*QvPV","LLGlk(HfsF4u8w,?_.eh","`:9Uj3WpiEBQO#I~HTcR","Z*s18])iJvBrxNFb[=i2","wsx#i<GUq&{a$yyOT]gB","dQ>9Knm1^g^_yEhu$nGE","P9%wJW=tjt^+cJk8a]U2"])) (ab (n75 ["He|y*<ciR9I57%})nYmA","\\C6GZ(4qt62^&}:M'1H<","`Qf=@W2f;CsnOPm';[Zt","au`<HO'Nl9b4atJFLeJF","CaD.;`5,FqsjI?72r3`W","6yBX'Y]EZ>fq}2l<OvX#","wP<U}+*GBQgN\\1g>Om1?",":\\I4Cj\\2|`3]>m0ppY6%","bDooZ`RRi?j30NKLViF~","m7@?ogwJ<=HIze:GSynf","lR*Gd>qHZ&(*oxZ(u'Cj","ZWG>due'2~YFGVGxwmrv","zv_@,?vF[ZZ9Ih'A*7IV","b#jOq%WkiQkDYdXq<J/z","`qdc8.7|mmbE|wl8Ua~L","no.m*SD4@XZQsX}lSPo6","p=eKD;H[r4*LIWlpC?EU","|BW/I(pqwN<:5~vv`w>p","Y1.2A{M0\\asT^Vj*kDVZ","*JxIy.N|C4a8MB~9+T/d","3m8pW8:`#Y}~s=928`PU","Yg&Y[(A$jo^z*h*gov4r","k?~;^J._D]wpCmIAN3Zl","O|8h;{u]=F*|g%yMr'Y>","P}B$a3v9G#i3<dhBhA$m","^s`<i14|+*(c~;~K+mD_","$p~D6OdxNKBQD~P{.\\P3","6@1E&5rqqGQM5>Ogq#`1","{kcA+cwA#g;3%fy=VcO7","{n>idIBzQy)R^SE%Bt,2","hlAo5YW5<zDK)?X1,:]e","z=511@hsL>,&?kQcRDsG","K\\nMsPm2Go;4MEmLa$YN","0?Mkac=nn_KG##oX:x+,","<}I1RRlDdk`<T/%TnOu/","VFd6&Wf3{'US,<E$8$Ek","0~R7g.jEMH)AX\\v;]Yi.","+SlcDCuq^r,#FAB0?6E_","6BxU<vCU]/IY|iFRrzNE","^>pINe}zc^M[be\\1=Mln","sTbw5[z=R+GB}.Oa_uVc","\\<C&]S]Kn:MzUcZFk1Z:","2agT$jwI={N<'lr`<Z8n","h<"])))))) (ab (n75 ["Gi*+P+lpgp7'slPuTMX+","l6KZUJiXF4j'ny0*RMo=","Qq7<D#<vM~1<%OA%QSl4","pt_e9Ni>w\\FAdJdA<,&6","?2HKM<m'D:Z,'qel,SYy","HV]vaGF(/OX6[hhX\\+8a","_fWoF\\BF=7D]n)h5BGHi","qj^;Ne@T~G~*W8\\_E<U;","w>gXH`O0NaS4TTMeWnz7","E,<Q..csbTFV3Pi~ki>B","Ntrr@SP`$/r9wu)H@R8r","0=eoD(HdC^Gwg4Rzrcx}","Gt$<0I],^ziR}KdNwA3l","ck9&hRvHHRvQcN_Bz0\\k","0ckuKI<zuXYVp9}AAn5^","[C_%Z{CE[niHGhywXO\\8","G8o=@cV_N/}X8+23SOL_","qYx,o%SQE0glB,wB`vR?","0GV:.*U2UD>6c0<3:Rr:","l'*)mH+r7NQZpQ;kY9O&","47E*BB}w+sG65D#jp8kq","j?.+TsMr1C*X]{Zj~soJ","M8OQs,&a8$Bu8F0f>nBd","m'_MnKts}i@F1?t}Uxia","y9sooX:O0d>Yp$QHG{Y2","fHaGlFNB/kBrlYu|$4?W","*5H#VoP8WXpW&z=;sOI,","aookBKM,<6mWQP=q<,_f","=wR]0r&MYu@uz[XE0:n[","'=hc4G:ahOxw9yB+Mq7W","p,w^I)N94l?tGbBdES4{","uF'=QIfa+l]L3dW|0ZtG",":3%CA}B$6DCaFlL_4_RU","u|oJ}>X.:w$k>68c%jIy","O2o$B@)z:|l`Oc=a:P_w","&V:SgWd82@}'zi`9Wd}m","x@^0`bmK71GKT<bfztl]","0V0dhg@<}=Zb)K'8:5jV","/y&Okr[M+=WukW}ig>Dw","wD6*Rx.IwWi`OP2'FKzh","4^`LBRk=+=e5_u7C^it)","=k^Nr..\\7Tc6Vuqb[vO}","?S%DwSxLIreK=H,zJYpo","q<cNi;ZBS2H$y}6}B4Nf","*1[cax5AOUacK^Y[8AUF","DU7vMe`B5=36428CjR(X","D4iFSs}:13'rPFcx<h/_","ND5,B,_L=e~0BQ3`7JQu","(cT'tc#[,m%TYSw(LMn~","`?CsD\\SFh_WW1e_.fI&.","=XHFf0$>J10h@u;,s}Zs","bvlX#mv`RZ1%lo^{D5+9","#*lFT||;Nn2/jUhcIL<E","M|^m/Z]/aUXAG>fN3$TZ","_=7Oj6H^:Bd5P|wp?:L\\","@VTcVZT9(bqrcysuzihQ","0}ZkF{S~WvtH=Bi`2jz?","VzCt809KvpJN@``(0=vq","U38B=;;6N(^OsqnK*C(c","2P=H(rz$2#p9r8(m<_4)","j4LB9"])))))) (d 93 (d 81 JC (d 88 (d 56 JJ (d 74 (d 90 (d 85 (uSQ 0x28fb1cc4f83b79fab2ac9f4785b05) (d 20 (ab (n75 ["xnXB'12V~^tSVp'.SIAn","&pZE;pdwbq?qRNX8o?e+","\\H?WQ$L/'_m2o4Z=K\\ay","P.LqZ(Yz;QXA|2U4~g/u","g[VYQR=5vU~I~yNOSYIW","kXyGb>H^`Wqn$Z7o?7y3","35^n8cWf]H<uU#5vi[x0","3_D2+mJWu~1VSVq7jS@C","_.3sif(&+EJ]Ck(RpLsa","~7<mNSlA5u1KUlTDNP`a","UU)3u:>glZ>?%i:>6jJ.","AABJazcB^'6h^}Uvj$$q","FB1?6<).)ss7=h2D)9[O","n_p.p@gm>b}|N4CBx3{V","zzD8iY/n%)EIWUgVCD/M","zcL]~]ICHPbK442ob78[","5=s'CG;~H4`THR2{dGc\\","U'G8E=BTBGXXelb9s'Zf",">#vz]>O\\N|zW'P[nO6k>","9a8M3nYr(uPn~tsY*4[8","uC_j)omGyH~H~9?%B$>l","H}#Y:{;nyQ'w^tbwoA[D","fsS,[$F==4c?s8tN$tUE","hMVZ;Ry+ioA;Mu&G'jP+","CL54o)=]6vzdq:'Di^^~","]RW]dcm=8gpaI6\\pD]Uc","c3VB(VbB.9qv_A|}OG~d","Q]8k'PK76SHW3(m}KoqM","*aLzQumb[R#,7Bz11q(F","k{QY0[ERL2?'K9~CJ4sh","ieb;GF1Le;`gqz}FZuR%","#]c1po~bSomTP3Wxc=*'","$ZGm|)UHIy\\zA7oPc#3M","*}sH''rrbWFCL~O@:}Z.","=Vj4m6eNM?H;a|JdRH_u","T}~SJ%HEKEh|#q33pJ3^","xotC|ScTk2~?>],yb,UP","=;xc|'<r8gu>*;cpkw]$",":.e=8uyRuiY/ve:IGr3[","n1g/%BL/>c*kA}k}zr1P","g.HyRm;hh@erNXA)oDmy","B8Y/LMr3*hzb|X+q=yH7","1KEK4z_Ht`&#Q(.[QSNK","Jm]YT\\Vw)9~8y:bN^G:V","/\\={='>~1QZ^Juw;QGJ$","F6wOB}asqZ(G+vHIGA0t","k+WWS$@n}eYf])bx1.,c","u#@dodA`zt'YnQjOBlB$","K6gpx18n4h[BF.Ka11&p","n2(L#a_>}o}H)q~W9ozr","jMWczRm5S}LfRU?c:DQR","$It,y[s7me>E4Iu+Y+u[","8YW2CNPpemH@e^$Md7ay","Xi@=A.NnQ`'9QjWLNt2B","jE_"])) (ab (n75 ["(|(bySPs1SjmE@=]%D<=","mgM7j@>Q[iqjFy81di{%","1TE~HF1.'4XG1c28G~kD","aBEuN<I4p:`^qALdl#.:","TZuE<O]a/+W{TyNt1rFk","n6A<zVu;N$gM,SaFs/F`","teR#Kk0hgZ#wrds[(xG#","}MwR%|YBq7?c~f=l[+Es","wK[LWmFJxW{}m+E$I9xJ","i\\#=YQ8YZ$;F2Q8,;pVA","Z(QP'\\HEmg7ew1/1/1q5","`8(cfL\\SVyB5jd+SNKa3","[N|`IKDR:xj#*o>=]*<}","9;~c(4QX.EYRuK`X(~9m","SKn'C3g#?05W207iyax@","Vt(CPy8@ac5R?UI2hUA>","P1<9/F.J#XX9l{YA8+oS","}5W^yVNRc6+&b8`rAhgR","5Gf$A}i2*VCax$a:$\\Zl","5${$(fe~s_q8QWHTJ2r%","S8g\\oqqxi+E+m4ba%Z@X","EY</QL$]G&s%1u%no,3a","OX8<hXU6:lfku:I8h?Sf","]O1]\\00YweqAV8Zy1XJh","nJJAzt6#ZF9n@OV+*m0,","oZxgJdKAZ_5DNKg.p?64","F@#.,`YV'u6\\'jxp/;3$","wW{rIStQ).;F8O{Z'[2N",")Si`5pH0$d3KzJry0c_(","ExXXg5E|X@4eKx|R_rT)","_erm>pL2*^x7<VsRRl+_",">s^'LX{>x~B3B>rgbt,x","hq+lxHq(<MdDwKB85vcQ","n#uf@8D^sSAbs,^49*MW","^GDJ4.O=u=_`aq2Q5jKq","Qg;Y}xrW>1bTY:FX{uRr","jZ[;p68m3<z1gfb.(>7W","&5.HNnHI=5O834pzgeoQ","L.wm*%HD;`gf+UxWaxvw",">Zvb^A<4Z9P'q=O/o@{L","i'Z9Tg'sGjMht`NwaitF","zu/Q|LqJX}ZGu.VS0rKG","\\mO92z~d]J>2@IDKG9BX","}U]CRy]RVF^"])))) (d 94 (ab (n75 ["$::QJ:UHv3\\KMv?$+sFI","@>H}KhxZ\\qbo]v]I4kqr",":ZiI]`[]*O(&I9Tt)RKC","0A&Jy#&%XybY/R&B'Awm","4YknYt3yY4/6u<f'|zLI","u\\T3:Qv+UTvvF}Z&mo]C","*:*3Cnuw:[=/#>M<jto1","RiPRNS#tp&'z?:[6^.[h","mH$uDb55^PS/vpqmu2*A","m'(o&uMN\\[p(7Si5sbdr","g>erYTK\\Dun)ODyt(a,:","s;PG}dWC'q<lJF_cSJVr","'{opCs&D~|8B|`6`<$hL",">JRtk7e=;sv59[X$>.0O","6TGeqb4BKsd0UpX|CZdk","wo1#T(>265t5=e~vFjku","\\bmwY&%kT|>@>4&yauk.","{4poAt?[@gFB60C%4FIB","5l.IQl;y+;I]8J8R;X=5","GSv{}6\\6wMIKYv=:Zr5s","H^H8'57(BfnZ$Z/@\\WG#","8{xAhy9ly.Om4j@`oR/o","S`xt(77GV~#?XG,,7Y$S"])) (ab (n75 ["K&[pwMN&K;x*?:.s3Zc=","=U0+DKeZ`n[QKG9C#y[p","+){{,Mui,QsS@S:('%J+","JTpqb5SA`>Y?'c<#$l|:","dp:jSF^t&Gnnq^~:>,`D","Go{/,VwiLcR8j11\\Z&z'","*AeBCUim;sKX}@t]nGB:","&la4_CEQCGjHcO0=Tk{J","6N/RqG3ya36M|?qa^_Of","'D5LBY^|I^7QI>iwogKD","]@+n15?X3Q`}L8v\\IQ^$","vD3u|Z1.k/e#(4y?X)_p","EW|DWOv___1B(R0u7EV_","9qI#8G\\{`(Nkq1XA_sV{","'aFXq|gpAJln=Y~<>)rl","C3%2/?bz?v(G,RMAeZ:j","hpAjQ$G,K^N^x~qWy^`M","Z&FkQFo#qow=2ule6wsA","oUozMmCQuSJx'b2I{c&3","EP\\1l$,gGN.[(G^m>x5w","4zaOoM(/30NN3yo][RCp","|Bz^(%%f7zFW0BwrBusT","V2IB3nEJ,pC%WeM]fCW%","fSi\\Sed=Inm@)9@Cw^*J","c/El#X%hA:9k9\\yoEkwo","G0(C3tx5E_rqOx1grmG_","DEhAHF3+g^OjyY#nr{*=","~ul?|lpga3]foLZ?#J%w",">@85Ia1Zrs'C<Drgsz0J","FxS%m~*`[W/OC9)#=UN{","qRz(c4'0C.PKu%]XoWJA","$(Gl<6WGJ7EfSu4u[,U)","Mj&:p^j}>n={$jzH_uBz","(+QE&94s6<5}&(J(B,xj","hVRrEv:N*q(Sv9b2r7U|","yL@}c@Cg<H*==QK\\Z{^l","qwe6<kVq]>wx_%#$mppJ","U)?GRL\\3eTt18i|?Ik/T","g~9tbH;J&AIgqSb*jS8V","'2%*08PEc_}nE/:40hw`","\\/kNEk4x{WXhe2?_%f9C","6f>SeH{N\\zr6;t2P*LaH","nWY1[Ass:YHEk}|VdZhe","}~<PzWx.%pupf0US?0Pc","%hNU\\Q747;*IgY~[;#ah","k0%LW%p=(EjSg3Ik:?)/","acA=}*EdZ#m8'5#gp%5?",")K<6Zs@um=~{%rmeZuQO","aBP9(pJ\\eAgL91G#EP?a","`f_&YcEFvL1COF/=|zt]","#$;6Rj\\BgjJ^IhMMJ$94",",e_LocIYjpC%H8c5].nM","HS09<K(&T{Xebf?fEROn","A{xsJdwa(GWPPBW)Qgll",">U3.$d>i0e{)47l_SN4.","U`rE9,ws]RtXi.;Lj,I>","{Bp@XwGAT/Kl*OL>j0x[","GULBiQ&bE7:[&gOF*God","T|nk|u\\&uRG4Ev~vI/b$","GB{1UgZqCI`3aE.6jJ0y","6](HOFxpRHO9TU]3C1bx","Q\\<"])))) (d 17 (d 4 (uSy 0x16f17e28be16d2d85f29fadb570862bf0d5840821655480199a0f7008bf9cd52a9) (uC8 0x1fd3fa7f8faf8fa7f8fd939f938a3091838411808f7a18f08093fb38a91)) JQ))) (ab (n75 ["1`4GltXU~32SCjDLMY@X","^.;]SA%88p&Y]af:BP=9","%;e|;jzLQ0K.^Vp]1#b*","3xEZp~)kNhUAOUyF_sSl","s[h~X0Xtc*#ut%fUC_)b","x%TH1S:p;'}GRt.i\\p7u",":o6sXy\\@(2GH5bLy,;rK","Y%3#l@Kyw(C@eSG$uMx<","`(o]R>g}'%CnB+Y{FQb'","2=Ajn}5Nun(%]'up$h0U","Si4hM&6+>_,xlhQ61s\\$","82Hgo~UX6NMtXd7R/45(","[Ii)=ely==U{kY>}N|1P","^+f_HA0y@72fWNRbk+5v","L+@4~DPCn}@[C}DO%?2%","S+S#]&7\\p[eoWBI8e3td","<hJ3@.f?Kl'%`wf=An}s",",%ZNwI\\y%AHO7}e=fT+9","=DdJn[\\wvG7zw;/57l1]","l7P1zIS=^;X5^T&6b(l6","N6"])))) (ab (n75 ["5Tm2on<BPKvK[8\\vzV5W","E`1hIqf;XW&t^CX1`k5K","L2Fgi$\\$8*vt{j(VfanJ","j,RY31=UDQZ>ppwvEn16","CWy|A=\\R]`xN4TRm\\4VB","q;_<~XN/0~cakVAvy.i`","U:F5U%4]*rEwyQRMNmSu","?*~zv[KqU3siL@.Smk:]","6s+&L>eBshez>q9m4fT%","L3i#P|XJdc(dh~'VSlWZ","hyB3/L/&oM;7J$/A5]N~","NK,XOqD*6h`7nV(`ag<b","<%l4AA}O>`V#sCsYrG:7","&`01K,M=3`V;:qBe[n=e","=@6]=O0D}uTQG`:kwL1F","A;VNRSg}#l}.T>jxI}$6","L=H,#M,WDmk/Qv>bV,l#","(vHE\\BLeE{$^3*w.$n\\F",")6bn.h*SW(..<Iu$~A&v","AS3XrE9elf~Puo<sY'er","6:&9%TG<\\fRp+`CVN0`g","O^43bsw/1H@PZ*N8%{VV","6^V^gJN|+MVULhO{M0&W","3?2cKA>[`z_cI`'KEIU*","C$(Pz_(E8/]PcQ1ilwS$","\\C)u:Cz+X*/Vm{Hf0n/:","e1feUYvp324R0/J{0B`s","9_h>2Wgy*u]9UFK+z,vz","Jta5|~BAv\\X]J]$QL~l4","g4$nnG9hn?EG3+:o6j[D","M6YvEW\\~cK\\Rxx4*^mdx","9>L^?zGb>Ng.jeig<$A6","<I7,SLr,$ZM|nH;H1rF2","]Gw*v|qkvKMYd~#fT6Kl","[%9]rZJ'Gx(p~epYVoX@","(Wny(A{2#)GR[T:9Y)ix","rQ&+{~|+qeYYQA[`b4f{","_~U#l/JT#RHDK9l%h?4S","fG35|?(eHh$Tr0E7YuTO","_8n0G*D:/R#2hOqd2P7g",";Y$4Pxf"])))) h (by decide +kernel)
private def a9:=tree85 d (fun i=>[JC,JA,JL,JQ,JG,Jf,Jg,Jh,JW,Ji,Jj,Jk,JY,JX,Jl,JD,Jm,JN,JS,Jn,Jo,Jp,Jq,Jr,JZ,Js,Jc,Jd,Je].getD i JC) (fun i=>[(uBc),(uF4),(uU9),(uBE),((fun t=>jU (t%268435456) (t >>> 28))),(uL6),(uPm),(uHs),(uAV),(uNx),(uSE),(uGk),(uU2),(uIX),(uDP),(uBo),(uHt),(s 5 7 15),(uE3),(uLI),(uBJ),(uZI),(uIu),(uDL),(uD6),(uFX),(uGv),(uSx),(uDN),(uFY),(uQ0),(s 4 12 22),(uM5),(uCZ),(uMM),(uGW),(uDO),(uEP),(uBz),(uDs),(uSj),(uC0),(uG8),(uHh),(uDp),(uLR),(uCr),(uZx),(uOL),(uIm),(uS2),(uLJ),(uGR),(uDv),(uKG),(uKv),(uJK),(uAX),(uC6),(uMa),(uLB),(uFG),(uHk),(uDY),(uDq),(uJk),(uAv),(uD5),(uBK),(uBA),(uCz),(uXX),(uA9),(uEZ),(uE9),(uA5),(uNR),(uRm),(uEY),(uIM),(uRj),(uJd),(uHz),(uP2),(uSk),(uH6),(uG7),(uCI),(uKD),(uLA),(uLL),(uN5),(uDC),(uDn),(uPH),(uDt),(uGb),(uI4),(uC5),(uTm),(uCJ),(uMR),(uCY),(uJ2),(uGp),(uVR),(uAn),(uIO),(uEI),(uSI),(uFz),(uMq),(s 3 14 31),(uJu),(uHH),(uIk),(uS7),(uAo),(uJG),(uES),(uDk),(uMj),(uJ3),(uTl),(uCk),(uPA),(uTh),(uGo),(uMP),(uN2),(uJn),(uK0),(uIr),(uAd)].getD i (uBc)) (uBc) 7 5 8
private theorem bm {c:Context} (h:known c (follow (follow (follow (follow uABX.get 55 true) 79 true) 83 true) 23 true)):False:=
 Gap74.udp (d 93 (d 81 JC (d 102 (a9 (n75 ["FcsLm&$wHaUEyS:?N/NT","&'A1g\\m'wh9TXc&X)gc^","3nS*Pu)4ER|uZz|r|nsw","0E$h8QF'RhAl2^|1@RB'","u<|J';eg/}:MKkz:i;,H","DYlyOn='N>;ix^zl<}]:","^]A1iNkEN]qrA,9R;#'r",",(oArE+:UH`eaefUVcED","58z7|/z2C^hiYdF|\\)[G","%(>COYgXEi?Pu~ZGac7'","EL4FrO~xI:7IHO.z\\4*E",">~)v;]V38%5rD~Y1K8h3","0bTj/DB/?(0=22@M_q6/","s7[%@9`wuGJiO<vaQ^%/","03}&C_W[OVe\\2,\\[}g|n","aWNV8{&<Wv|tLbJ;Mh`F","ooM{1%=[oWLT@(>I+5[_","HI)*B8pxcyj[zd*O3mi3","'l}Eff>H>UZ}|cfEtWbK","[iKSjQcn6=w:kF/Wb\\29","{^(R_:Yb{J/3i,U]^A+j","j#p*Z\\,GkokK/9J&)oIB","(z6$OjS{h<S:s]R7/D,U","s[qm$5:E&Po8$xjR<Ac0","0Ue'I6"])) (d 74 (d 68 (d 96 (d 56 (a9 (n75 ["=:u?er4I%,0m[1r(+Co","R0njWjuH=~9Tw6ySRGd",">^0./}E}>;CV0P#^l%h","@P[SM&J}v&/ipSbh9W"])) (d 86 (a9 (n75 ["$x%kTjiYWgomz;xVC{b","j}PXUj_`7)9XsfHdoG5","y]p/H'8]uHv{[q~bd04","Mdgwp$/KTEHQ$_n<z(Q","ZZUtkBJ5TxbVZ)yV,}G","rQ0H\\)+=G:6cZDM|7'(","=s)Bhj8Y>/P,i4p:RCO",":7Y+;aRe{Y7,=TD3V*q","Pr&lz59dILSqE5$|#6+","O/&qChtb]awa;AJv"])) (a9 (n75 ["I?8H*p%2Aok2YnirD{r&","G%D4)i8^9*P5;4ZdPMX<","'z\\g#)%0S=;8DQq*.Ox?","C>mvrC:oe;nG\\2c(z2<J","](B1)BZwuJ'#refSq$x;","(]QNV_4L*ZQ)W^+uv`[}","8tIq,_kfv(rRU(qf=.<z","GiujjPn7|@H{N[5\\UhXV","AFJh:G&ZFjT|gw{'l{k#","w+iEMkGU9xR6NxJrNin$","u{>cr=Ua#8_oJjnfHaXN","IFDH*VQ16E%p*0l=}nOr","vecGY'akD.01Qo6h7}GX","f+Z999.V)L/H3dKXD_ev","Vmd.79{$]rXB+@SSzEAR","w{mH5>epBS)U9x671)st","Q\\1%\\Xm|8sMR`Pk?6UOr","L<0*f)o2{bhGyqu)w)~'","GB^{>b5[i&;L,@9QpR\\U","\\\\[,d2(w5c}S0FzG\\>|?","L<Yc:c]z\\Q5wi[V\\D=r`","fCitE{Ky?@#,qUGiAm)b","WxMxFj5{c?b3wSV*2|4`",">N^`*kxJ(?sGk\\1F`d<e",">jHXb>37IXd%SC6LQoAj","oFbA%*ehieeau,h$.Q3>","/WY*Au=QstJKOWn<$n?6","Al,Jo][ROcr~:3HsQ1P%","$D%|<`Kn^/6#[Ov'l|Y9","j=Eo90/#Q's69~cgEbo_","_8p?Z<h(IuO3QpvtmPij","%O1545@rhsAS|2~D\\4lX","7EH)CzmViSO+:ul#^v#5",">o0X\\\\E{C|r2T1VoFm6]","zu9$KGPWU)zL]8_,[|<S","py=2;OV]89AkoX_x4CdA","&[Dce.`I/\\43*SwW:U'q","]kl7=?LUZ'@wT>HcAjX4","FY*F@M)]M)69i}d$?N?S","QdwePKZ>^WoEz$s61+<:","*cR36&]wF&]V~HBc=T>}","lhhv.2R750'z`*>LlFs'","~6,9CPI;31o5wOwKOvEv","gKBOh1:<xFzY90:T#YOG","4~|\\#r2RD1in/21zB$`J","cbK$7Hnklj3gyEy^1[lJ","l;3hB+zt%T#z&5?/~8s'","'i@@4fZkiB@*^[~^DV9.","jMp8JPiBIIaz^8TJw=ni","2+;IhC$1]UF_W7<k67BG","l;1=:#id=9<RA#1h]W[[","4sfW>V&A.0FG~i8'`h@c","2[~hB[Q=v$Gpu,HUk[rE","8d4/shR3o'8eZK>O$<}E","GUrNuzDG/HtC_|xXDcZk","DF4mdd3&zY5}9jk5p6M&","8Vb%@ms~GS*Y%y?P0^Bv","61,)xADUM@L'`nkd(@sR","YqW,.,k'8U&`,+6(~8#6","+U`@vHSeP/>dnRl~Kt]D",">z#mtk)3[~ijcta|9,lt","#E~(8pi8JgDdYKZ|o,Bc","E|^:GElzJx.p}W=NzR8*","EGNXl"])))) (d 56 (a9 (n75 ["&~#G{Is0&,^ZtP5On|}~","y*3:y,eBN=rf1<f`^]vI","Z+H1cVeh,@r(^{1Eb4G"])) (d 87 JD (d 98 (d 99 (a9 (n75 [".*2laG8FVU:[yu6fGTtC","h@H7U6p6DhmlB9gPVB8F",">Bvv18+mGbw_pbC%f{Zs","UPR|zieKQ*C;TY+S%92p","?9P^0SC&k7.Rs{pXy}92","M0#fee8J=|n6YGb<>]f(","%e1gRx|,h(W^|dMGwfGz","g$z2qk)o`{$[I2rA+Y%r","FE]`nng4ako]5cq*`Y;a","EVc'|iPH|:8NAs$?SVBF","X,X&b@A0$r46'|tRCUi%","^(dQ~Qv,|%[NWkIMArHU","il)jSWbV'q2^vox.)1KD","HD;6E[3%v}^%~]p6KM`I","*9zcM;kNqw.J+<hdfd<D","H9Qdh/r*XH}5*Rqe<Ki]","?F3vbh2:gD"])) (a9 (n75 ["UzZpviiltqZrfRd;QD8|","l=QuSDA)\\ruPQp9qGI;t","S(d2pjE2+h#zi[s</MSO","xKw>5<ldthw8USU,#fwZ","/O2lq~5]3Bb~=X3erqSf","XBQLO]c\\8}sAb<`8}@G?","i_X=2&k%'Ma(dr^7q0:i","5a,H1Y(y9HF8r3pF:^X|","?Qwb(nbF6{k}FCzt?I%d","<A'TEG[<~DoRVWgI6bwX","A^VR|sF&UZ|^D?Ju}/0)","}&`LVw)nq[dFZSW(8[fY","`yfgT^2~7\\O|,)ZJ^y>Q","*Jp;MJQD)w9*^t$g\\m2n","2^+}q`m4&`'ooc=ANEAh","|(aDDu~|f?SP2,0E<k#e","ayR;w#U_m,HA+aA4xcXh","ykOX8'6Y]]0kIda+N*DM","*dWu2G8.Z}/[YbWTLg.m",">@[nLcM#v~P;RGW;_//|","./^En{I,BaX4:D,fd?zK","c1+ghh0~v@wp/`L'^vwP","JKI7)r8T4sY31.pi%}y<","ELLDu`<~F}?_$$qA~iG;","\\mJ>UO=G=Z0ak0yWJQLj","6fa%DZdkLX,_^dOp=qsd","UqC$q4U'1^Bt/e;6;;;o","nmg.bWnnLb9J`|IeGSk@","CIzov;fKqE9@@J%e;M</","EJFj\\@ZQ$VZ|LC'?[q}0","XWDuMk1IKkr1T7HL?KU*","Z=Kj1%c)w1CJNh.U.5{%","Pfo1HfQ>71'[=<Io>I<;","[AHuk/hig=k5W*<HLaV|","WOIEBBk}h<$a`'A%=l.P","hX_u.#k`@#q>[TfF5[_6","Fz?_/?xIg12ege#Xq48K","4yX.?<||5N',KDD@xIs@","u>r~BKYHa2kc%wCt>o@}","i%@l8*Io51GK+.FuH{ol","\\#kt8$x){dL.;F0(NEnV","p<apx./{`Rv7Cm=AEft,",";_\\TQr5JGKZ92<a10'b\\",".U]u1(Y'QC|vn7u:Wkb$","M*i\\jsMqPg:?G]u(se<k","{%Ck7&OB47mMVhJ?scSd","'J&_H{FY0j'z5?Dp6E'#","@/^]#$BWf@^P/4OntX^q","_wvRtaIHNw8Z(T$4*vmu","FkqAx*n\\yN?85=.<lQ/G","Yr)NF6'M$RHl6MOafw=g","]t`IF3\\D#U=i>1Qs}<~:","g:NL/7rUUA@F?J{K`fck","Hv7:/F\\Gut6r}ceR&gS|","x_mvC+tPx5#_;\\tn3O[=","jNSWuFoUQ|ydU#~kBTf)","H8rlnu}n@++MsXkoATKw","lX0UMAR~RA85Eqadmm]$","w,Wet0b8%)&hOzzK[=_=","zwjHxrfaZXQ`J^Z/O$',","hkS}c|h]%b)k<H,*um>$","*%gBNe}*9a[#hG>sZ~a/","06>\\1Oozx0/sg}%5tj^D","l\\>(&%+w)c+XFy^b9/xk","Nq\\&)6ZwAU=G|rY8~;1V","Jn`l=bG^]l)[@LSf&8hF","5xW4g~:Q9iQl9qNdTAE^","2~{U)6wq:)umehT|w;&,","PRFq`,]N/T]D7[;qtZ:x","l/,f,FU~0+[q^>[_EO6>","ILy{.fQiZ5vQLwKGw#;l","5fA#2<o3ImLtagUGm;n]"]))) (a9 (n75 ["XG5n&>4R.cLL^xvyJSXk","e188G*Fq{f^T{6zy$iLb","#Iu4EHCpv7LpKq3/zFFf",":?$eP9Cff2MO@2:o]aX4","f:ZY>+~4[x~&>B8_+&/Q","]*C+z$_g$6'h4c,dK4t^","%BllI:`tZZ%I2KEPt1ay","9\\<X+LwvO|OD1Tp_6G7e","/)dNg5<#TJS}Ry1)vNu&","R(D(_>K7WHB_Dg`;*D.@","*|y@]N'Pb`Ri|gX,JY}X","M.HB$b3W2qHZYkCQ:W>v","I0\\JT]401Gx/W2)/DTZP","ADGtW}m0Y+|_]2`Gt}2C","\\}//*&=P+OiM}^+qR1tF","T}2*Z7lG+z+$EVo=}g_I","+p(fH_|pV\\c4`|FD(6O`","mD8p7W~m(T&`whE3:J%k","U*'nn|$doLS$q8{*0>n+","zIS{hl1teoS{#`K`m>eG","KU^l(SICGQU^ck?_{qpM","~y3:%AU}CvT\\F<EJ#{1&","U83>ew7UhXfO8vFJ8X`]","de=zaQ/6j~>7.J,%+i~t","O>C`#He)b=M@>M\\0ljTz","OCQLHYXs>J:'G{IM*tBg","xK_$)hJ=HeiH0]U:Q/v<","fqVw2Z(fbIwEtFwn`/eN","tmnzj%X%>(?V?\\eYesi<","{,37=ag$r[E1BSH73h:*","Pz]+~ONb:DTr.u5EnL\\|","z%@"])))))) (d 56 (a9 (n75 [".A_%b<r_EaGvqgX\\i:p+","xD??|q{.#CuM@gV_4+Qa","NyVFT%9+18)mJY(('V0\\"])) (d 87 JD (d 4 (d 103 Jn (d 96 (a9 (n75 ["$E}gBlmszyuB]])73'e3",";tWnYQ`+xZS2HwMW&qry","aL>s2Teb\\OTVY*Eji%_U","Yr|1~@W?CjgNmHN//Pug","vM)?')lrDD3NsWUCZkeX","7wSEPY}S|[+Iegr#4cff",",G2?ZK|43to}>WDlt)z0","f<,F4Osq=g_C]jnM5k_|","c*bbhqjJeXwY#gGL7a26","7J3h%8x`8Q/WYh{d.f#g","p'rxtxWb_7t5U'EkOY2o","<M.C2t%13lSg7xyXl=>t","s^,qxjP%s0,\\0+:0|u{Z","tD_=|<v2:\\5H]@SWkvN1","~pxb:FrKK8err`r=Ct79","H#Or0U/KY]\\KaJ:ClC#W","7LZCg4egDcVC;=R|R|;(","D&r%o'IqPEOR};]}=pw+","mKKEw(z|LtO;_'7),C+V","V*4x%`6LD&@9|e4k2|<+","hRQQ]fEXN5|wcUKuJNjm","F@]yX5u1u?z3{*f)N6*2",";r]>d[FEjXq6PPqsMh0u","u@X22Eq*Kk()R#8cQt'l","=|P#IVIg6{;O;fR1mQPG","J#`PhuvPF6Oo(p|x[4Kw","G4;=FZ\\%s2$5bzLc=y6u","{TbALfZ4I3y);\\m8A+<C","D'Q6l(.*&c\\9{)4z0iZ?","krU>R(<1[w.XN7K&9d^N","IQN8Rjw@>\\C[Y(o~@3\\v","$_jM>?mKMsR/Ux|Z.#LH","6(qub4ZBsEr@X/8)R3MU","Z9,r`K6QKesA?A&$*lz)","M_)q=rC5q%uK)|O'zld5","VH^NgUs1LBe]*'4D;6z%","'?h93jQd`DNxytAeDVW6","]x/`_z8^7.f0A%WIt>f=","#8N"])) (a9 (n75 ["$b^$;RrOQDf1y~FSuqNf","7R8N%`4.#A37u|@,6*#0","w%oRd=N3v5~Gg*Y{pi]c","ia^5q(rb;D&KP{|rs)69","gw>C]1<R(6Ou>SBos'u=","8p6a9M3AT;ypp+dVN6b:","reCjRg7>6Y4O2OOi<mV&","lbr4G#mMm&cZzkJ02*Eg","3Xccn=r8PhC]?A7_qpbp","/q.M%UV>>[wA)~fVR=DJ","g$Rkz@t89&`8H>>2YqM>","btsB(b`WNV|9.HYtX6fG","?WJZ=7qe`SbQPUzgE0Uw","B3K>v2#<.sW~Lk&[jT&g","oaL|H(YMdp\\yhx7GVAKR","XC$`&rS^DOiC4$cxOB.a","gU$v?SEm(|>z<RWnO&~/","FBNqS|LizMT*X~UM8fgY","Yqy}\\GLZ))64'po54ai.","f]=;wY}=qMX,}6Bsgk?r","is&D$zc_^l),k<S>ndLX",",]DpX@,DPC,KsLv`s~A(","4pOfmzAE9BX\\`C:Xq1SB","n#VtaF?)^wtp*(8_R,Uy","SC8.YGXtPA4XIvb54{K$","EgQf7V,Ub]2@)@<.Xow2","REq=y'#0W)+C]l&r4<Wn","%dx)V}BRpsd)A(=;V.E]","IGm}|~0;Aiwr$#=aKX6$","0?';eo@qG+sb`Bu11lYn","vheocf}5c~uH`tSlo<_F","g\\_Gf(S=eZ|*+frk3lf1","n</\\pF{|?Bi6g_"])))) (d 97 (a9 (n75 ["&OMZ=^S_%TAxjul$j;f4","djIFz#Zy$_5:Te1}=56J",":l65N~EVo;o|q:6|bNjN","Q4f;@wWa/iprYVYygF?g","C`.(iB6)i#&T#y`UH%MD","=M;?MJ[?M*,`12B#.%>r","\\r0qr^#M=2`~\\tLAyrBX","Spyq{n>y<fXsZ6KH_uNK","(IT/_]k^g=dODSO_S:bp","V3{(v1+BJV#,{:_uv[Xi","o:63F>d9CCIPmp]iafj\\","JBAgfPl<#QW%w_ftoo9;","bhU^d`]f;d3:(F0'.7{u","[a]|w:^b=1.X\\n37:;II","y%ZNo](Gk:v{w)Gv&g'C","kVHr0g%FkG]Szh),WomV","fI[e864goS=s'MQjCe(U","&cZ]2Jy0,bv9nBq{,qKt","j~$'Jd7[\\b.E*Z}F:&VS","vcw3,u[8`#_{(e7rM09f","vWnVm:^XvsTl%0SGSH/@","{FCf#:H,T8XGb)q?v|km","$z0SGaA'm/YQ2+cNv=$?","}dcP/LgQa'S\\yNdjj0B[",";{HQ{g=7Re#*U%kjloAa","9V=`WE5,iU.l0v*w@/pn","/)`N([/}HEpP9;)}7dF0","'`Tx7p814\\}p,d`N.xYp","Nw@.PPP\\%?],aa(}2D&l","+/g'k4Z0L=C,9'TE;md8","$&;%d_{K1Y@R:dJW5oK;","9'WK@lkG'?QX6,_zjAc7","n3?aMVc+cKXP?6:?F>**","sq&sA(<.)~<})a\\ef{;F","W|TM\\+VM3Oi[&g'ke/W)","|[y36>k()hp(X*@^Bl5e","`7))I#{fM.]p:35Yx'>1","?,jP`rX?_y'5Z34*TEgK","v]egvV=8[oM2?w<RN}*`","iw)qi?8nb[903/poi:.z","Iu>y4rcn7:FP?#y5CO8l","U8)NAiJSCE]LGb~mIR[,","78v<ve^e$hJV3R^U;3*#","3GiU~|bhVQ&C|B@7KOW3","p>8pg}j9{~V><iv&?9JW","u:f++Kb(n(sN*MRO1`6m","nylIQm/M4JJ.jMWvqAjV","#f\\#8ni%SBfn58>v(?uv","WtPCS2d~UAmWVf*jY9Ec","cuM&%9#cgAyu&V._|qBM","g$Yx9]1H(6T$sD'0)Qnk","lU'7++`s*Gb<?\\$bf&Xv","=NNYm[xq*lx.4]Ow5\\x_","`W:@ac=RHYTw/LVK;Z&,","Rw0nQo7L,ddUii;A_ZMj","d3btfUO:p}?\\S3x/Xa3r","#0LQ^("])) (a9 (n75 ["%E;yKI/Kt@L&tDqHY`CM","pE@H#SY__'I`jrb?|~:5","mxCZ=j(F=dpx1/J<kWua","*cR:~\\Zf5Hhdph5?@HBs","]IU]]?HRObb~;bGfdVJb","3h+|sOk*4yRp@b_vnWZk","yD04%>=_^K+U=C\\qX+8A","H9Xq+SODk2N8u8+,Cgj$","7zko,|QRk~r[3+1%zyEv","1}yK1Tp8x6$7Vo[XQ6YN","C<+i7r#y>:,4QbpWj}\\T","I<:B{<;Kt(&$fHbALNQ@","y*(7Z'R[J@jrVx<2nK#R","seq,M`H0@,@r0&laV{e,","&*DtbMkY?JP{v{K,jbzg","I&$9&JS~m/l}T|=iu:$U","XoOXUT7[cf0jW;6AI]7y","_FaZPrv_\\)|'t.rrEbD\\","%(0`T\\n{F8*cs\\n_e{O<",":C&*Z9l%c25Uj@M:v8':","p/#^870a~WD>ni7&vgrK","<xB3GG4hg%0'*`QbHH4t","(V$VgomqiE(&m0^~V?.p","S@AN8yG^h,<bSBxAi;Gz","eaAq$s7o_`#r|,,[2JK?","Gso+fqKGrSBT&gJ5JD,r","5Md5VGd_cx9PartlV>)Y","@o.k.u=JCe^vmIDrqYb*","qqpaJ|8*Y_tPT/dFXO'J","Mw/hu6fdM)*t}]w4HHC/","7'@t%qz:xYx|>5+5h6Nt","^g}V_{+SE/hTB?7d<1$=","*mh^]G@8Pd#&4z;LpzxS","q*_)cU)lh6}j:W]tHN*6","Lz\\H$`CUwuEt:EKt]?7R","Q:Sltc%,.ocITuD&:]uS","+Vt9nN6Yy]llXKF(VwaK","6GB;+~\\<@,v|xgX\\2bSx","?bWBurU]U:m`hg\\,ZLS}","=vo(PX[0*>&nr,?7oSu$","S|kPs"]))))))) (a9 (n75 ["%9Q{t8NaBrg[vT{on5]~","`=QKp,CB(/nsrc+_7Rdd",")`}86ywDiJi|\\TGVZEn9","vtg8TRn<_iocjJ5KQ3Mb","YbnT~6L.xj^j+=p}bS/\\","SAPyUb\\2MJO;}S}IED_8","(]0Ge=3,3#Gfl[(0t#2S","EE)j<7{(*kSYNa1@g*)]","]Ait#_mtQP=bm41wyKs:","2LAA+l<*b<6na#ZMX{24","NNg5y7~|]lvI(x`{4IpE",">IA}R6ZRz?av|OX8neOk","Hdaytyw\\w]v9Jp&Lg:<|","I~g54v2(Io@J25{]XZKl","<d2Li*`yzqqyj'cOgrT{","xun6o#a0%&Z{&Hg3e1nW","zWpxE(h;xo0~y@\\~~'PH","ESiRT?:Cny>w^f[vgDiK","_`yWz#wd|]odD(<HN"]))))) (a9 (n75 ["1ZBgW^1EjY0^#RbsP9ES","lgcZ`wd1$Ejf+U}V5,+&","L_x9^C)V:5~>48'?SKa\\","}bPT^{7I*3X1g>xPQSYy","DBZG)c)l4[76lbuf]{O3","kb>vuwWS0m5m}P'24gk[","~2U6ChsvArkS:DYwKA:X","M0xL#Gkj/;PL96zvG#;=","w+qM(|4)DQlz7;Vw4u)I","S?:_J8DAOOUceB>dIEaZ","&w/[C49wqjuz5fz_4{[<","ay^Pc.CB2i2c,W>|ZC`|","mSJBczo+YB4$\\PGCxw<0","Z[:XmI%L"]))) h (by decide +kernel)
theorem qRD {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37:ℤ}
 (r0:xce x23 x12)
 (r1:x92 x23 x12)
 (r2:x85 x24 x12)
 (r3:J5r x24 x34 x23)
 (r4:J4V x24 x12 x34 x23)
 (r5:0<=x26)
 (r6:xK9 x26 x34 x12 x10)
 (r7:bZx x26 x34 x12 x10)
 (r8:xce x26 x18)
 (r9:x_w x27 x23)
 (r10:J5N x27 x23 x10 x21)
 (r11:J8u x27 x23 x10 x21)
 (r12:x9g x28 x10)
 (r13:x9g x28 x27)
 (r14:J54 x28 x10 x27)
 (bI:0<=x29+x37+x4)
 (r16:0<=x29+x20+x5)
 (dB:J4x x29 x37 x4 x20 x5)
 (r18:J76 x30 x32 x37)
 (cV:0<=x30+x0+4*x5)
 (r20:J5y x30 x32 x37 x0 x5)
 (r21:0<=x25)
 (cZ:xK9 x25 x34 x12 x21)
 (r23:bZx x25 x34 x12 x21)
 (r24:xce x25 x13)
 (r25:J5w x4 x5 x14)
 (r26:J4B x4 x5 x15)
 (r27:J7J x4 x5 x15)
 (r28:xcH x20 x16)
 (r29:xcH x10 x17)
 (dP:xb9 x10 x17)
 (r31:0<=x10)
 (dI:0<=x21)
 (r33:J4n x10 x21 x31 x35)
 (dS:xAz x10 x21 x31 x35)
 (r35:xcJ x34 x31 x19)
 (dQ:x9j x34 x31 x19)
 (dJ:0<=x23)
 (dL:x92 x23 x34)
 (cU:x_s x12 x22)
 (r40:0<=x35)
 (r41:xAC x35)
 (dN:0<=x0)
 (r43:0<=1+(-1)*x0)
 (r44:0<=x37)
 (dC:xvq x31 x11 x0)
 (dk:xK7 x31 x11 x0)
 (r47:xcJ x3 x11 x20)
 (r48:x9j x3 x11 x20)
 (dp:J5G x34 x23 x12 x10 x4)
 (r50:x9j x24 x10 x4)
 (r51:xvw x31 x19 x10 x4 x18 x3)
 (r52:x9g x32 x28)
 (dA:x85 x32 x28)
 (r54:xKG x32 x5)
 (r55:J4p x33 x29)
 (bJ:J5T x33 x30)
 (r57:0<=x19)
 (cW:0<=x20)
 (r59:0<=x5+x22)
 (dH:J6A x19 x23 x10 x3)
 (r61:0<=x36)
 (dU:J4q x7 x22 x10 x4)
 (r63:J4K x7 x22 x10 x4)
 (dj:xKI x6 x31 x19 x5 x10 x4)
 (r65:xKF x9 x31 x19 x36 x10 x4)
 (r66:J6B x9 x31 x19 x36 x10 x4)
 (dK:x_o x7 x8)
 (r68:xgy x8 x6 x9)
 (r69:x85 x11 x1)
 (r70:0<=x1+x11)
 (r71:J8L x19 x4 x13 x1)
 (bK:J6k x4 x5 x14)
 (dT:0<=(-8)*x15+x2)
 (r74:J7b x1 x11 x19 x37 x20 x36)
 (r75:J8t x19 x37 x1 x11 x20 x36)
 (r76:J8t x20 x36 x1 x11 x19 x37)
 (r77:x92 x20 x16)
 (r78:Ja6 x22 x33 x11 x17 x1 x5 x2)
 (cS:bZV x17)
 (r80:(0<=(-1)*x10+x31+(-1)*x9+x19+x36+(-1)*x4+x15\/0<= -1+x10+(-1)*x31+x9+(-1)*x19+(-1)*x36+x4+(-1)*x15))
 (dF:bZV x11)
 (r82:(0<= -1+2*x23+x12+(-1)*x27+x10+(-1)*x21+(-1)*x17\/0<=(-2)*x23+(-1)*x12+x27+(-1)*x10+x21+x17))
 (r83:J4Q x25 x13)
 (dM:J7w x14 x15)
 (dD:(0<=(-1)*x12+(-1)*x26+x34+(-1)*x10+(-1)*x14+x15+(-1)*x16\/0<= -1+x12+x26+(-1)*x34+x10+x14+(-1)*x15+x16))
 (r86:(0<= -1+(-1)*x17+(-2)*x36+(-1)*x7+(-1)*x4+(-2)*x14+2*x15+(-1)*x20+(-1)*x16+(-1)*x11+x1\/0<=x17+2*x36+x7+x4+2*x14+(-2)*x15+x20+x16+x11+(-1)*x1))
 (r87:J9t x17 x21 x31)
 (dO:(0<= -1+(-1)*x12+(-1)*x5+(-1)*x20+(-1)*x17+(-1)*x15+x37\/0<=x12+x5+x20+x17+x15+(-1)*x37))
 (r89:(0<= -1+(-1)*x21+(-2)*x17+2*x31+x35+(-1)*x11+x5+(-1)*x1+x15+x33\/0<=x21+2*x17+(-2)*x31+(-1)*x35+x11+(-1)*x5+x1+(-1)*x15+(-1)*x33))
 (r90:JeG x12 x17 x31 x19 x3 x5)
 (c_:(0<= -1+(-3)*x23+(-1)*x12+(-4)*x5+(-1)*x22+x7+x10+2*x4\/0<=3*x23+x12+4*x5+x22+(-1)*x7+(-1)*x10+(-2)*x4))
 (r92:(0<= -1+(-1)*x17+(-1)*x11+(-1)*x20+(-2)*x5+(-1)*x22+(-2)*x14\/0<=x17+x11+x20+2*x5+x22+2*x14))
 (r93:(0<=x5+x7+x10+2*x4+4*x15+2*x20+(-1)*x16+x11+x17+x36\/0<= -1+(-1)*x5+(-1)*x7+(-1)*x10+(-2)*x4+(-4)*x15+(-2)*x20+x16+(-1)*x11+(-1)*x17+(-1)*x36))
 (r94:J53 x18)
 (r95:(0<= -1+(-1)*x34+(-1)*x19+x23+(-1)*x11+x4\/0<=x34+x19+(-1)*x23+x11+(-1)*x4))
 (cT:(0<= -1+x23+(-2)*x12+(-1)*x25+x34+x10+(-2)*x31+(-2)*x19+(-2)*x37+(-1)*x11\/0<=(-1)*x23+2*x12+x25+(-1)*x34+(-1)*x10+2*x31+2*x19+2*x37+x11))
 (r97:(0<= -1+x23+(-2)*x12+x20+x16+(-1)*x17+x11+(-1)*x3+(-1)*x4+x22+(-1)*x7+(-1)*x14+2*x15\/0<=(-1)*x23+2*x12+(-1)*x20+(-1)*x16+x17+(-1)*x11+x3+x4+(-1)*x22+x7+x14+(-2)*x15))
 (di:(0<= -1+x34+x12+(-1)*x22+x0+x20+x7+(-1)*x14+(-1)*x16+(-2)*x37+(-1)*x23\/0<=(-1)*x34+(-1)*x12+x22+(-1)*x0+(-1)*x20+(-1)*x7+x14+x16+2*x37+x23))
 (r99:(0<= -1+x34+x10+(-2)*x22+4*x4+(-2)*x5+2*x7+(-2)*x14+(-1)*x23+(-2)*x15\/0<=(-1)*x34+(-1)*x10+2*x22+(-4)*x4+2*x5+(-2)*x7+2*x14+x23+2*x15))
 (bG:(0<=x12+(-1)*x4+x5+x14+x15\/0<= -1+(-1)*x12+x4+(-1)*x5+(-1)*x14+(-1)*x15))
 (bF:JeR x14 x15 x16)
 (bH:(0<=x4+(-1)*x19+3*x15+x1+(-1)*x37\/0<= -1+(-1)*x4+x19+(-3)*x15+(-1)*x1+x37))
 (aA:J5W x17 x4)
 : False:=by
 have r:present (jYj x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37) uABX:=⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,bI⟩⟩,⟨r16,⟨dB,r18⟩⟩⟩,⟨⟨cV,⟨r20,r21⟩⟩,⟨⟨cZ,r23⟩,⟨r24,r25⟩⟩⟩⟩⟩,⟨⟨⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨dP,r31⟩⟩⟩,⟨⟨dI,⟨r33,dS⟩⟩,⟨⟨r35,dQ⟩,⟨dJ,dL⟩⟩⟩⟩,⟨⟨⟨cU,⟨r40,r41⟩⟩,⟨dN,⟨r43,r44⟩⟩⟩,⟨⟨dC,⟨dk,r47⟩⟩,⟨⟨r48,dp⟩,⟨r50,r51⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r52,⟨dA,r54⟩⟩,⟨r55,⟨bJ,r57⟩⟩⟩,⟨⟨cW,⟨r59,dH⟩⟩,⟨⟨r61,dU⟩,⟨r63,dj⟩⟩⟩⟩,⟨⟨⟨r65,⟨r66,dK⟩⟩,⟨r68,⟨r69,r70⟩⟩⟩,⟨⟨r71,⟨bK,dT⟩⟩,⟨⟨r74,r75⟩,⟨r76,r77⟩⟩⟩⟩⟩,⟨⟨⟨⟨r78,⟨cS,r80⟩⟩,⟨dF,⟨r82,r83⟩⟩⟩,⟨⟨dM,⟨dD,r86⟩⟩,⟨⟨r87,dO⟩,⟨r89,r90⟩⟩⟩⟩,⟨⟨⟨c_,⟨r92,r93⟩⟩,⟨r94,⟨r95,cT⟩⟩⟩,⟨⟨r97,⟨di,r99⟩⟩,⟨⟨bG,bF⟩,⟨bH,aA⟩⟩⟩⟩⟩⟩⟩
 exact (bk 55 be (bk 79 bf (bk 83 bj (bk 23 bl bm)))) (load r)
private def uAWI:RArray Formula:=(b 57 (b 28 (b 14 (b 7 (b 3 yP6 (b 5 (b 4 (l (q (a (a jVp xmJ) jVR))) (l (o yDV (q (a (a jVf Jap) jVU))))) (b 6 Jk3 (l (q (a (a (a jVV Jap) jVI) jVB)))))) (b 10 (b 8 (l (o Jjf (q (a (a (a jVs xmJ) jVN) jVD)))) V3p) (b 12 V3q V3r))) (b 21 (b 17 (b 15 yBf (b 16 (l yP7) (l (q yP8)))) (b 19 (b 18 (l (o (q (a (a jVw Jgn) jVY)) yP9)) (l (q yPa))) (b 20 (l (o (q (a (a jVy x8P) yx8)) yPb)) (l (o JkY (q JPV)))))) (b 24 (b 22 (l (o (q JjY) Jic)) (b 23 (l (o Jk4 (q JPO))) (l (o JRC JkO)))) (b 26 (b 25 Jhp (l (q (a (a (a jVv Jap) jVI) jVW)))) (b 27 (l (o JhN (q (a (a (a jV9 xmJ) jVN) jVx)))) yz6))))) (b 42 (b 35 (b 31 (b 29 yFr (b 30 (l yPc) (l yPd))) (b 33 (b 32 (l yPe) (l (q yEa))) (b 34 yLd yLe))) (b 38 (b 36 yL3 (b 37 Jia (l (q (a (a yFx JjL) JfW))))) (b 40 (b 39 (l (q (a (a (a jVD jVx) JiH) x8Q))) yD0) (b 41 yD1 Jh8)))) (b 49 (b 45 (b 43 (l (q (a jVR Jj4))) (b 44 yPf Jk9)) (b 47 (b 46 yDc JgS) (b 48 Jh6 JQ3))) (b 53 (b 51 (b 50 (l (q (a (a jV0 xhL) jVj))) (l (q (a (a jV4 xnV) (v 0))))) (b 52 (l (q yPg)) (l yPh))) (b 55 (b 54 (l (o (q (a (a xmJ jVR) jVN)) (q (a (a (a xmJ jVR) jVD) JgZ)))) (l yPi)) (b 56 (l (q (a (a (a (a yD3 jVB) (v 4)) jVZ) (v 3)))) (l (q (a JfY jVu))))))))) (b 85 (b 71 (b 64 (b 60 (b 58 (l (q (a JQd Jin))) (b 59 (l (o Jl1 (q (a JfV jVd)))) (l (o Jl1 (q (a JRN jVa)))))) (b 62 (b 61 Jh9 Jhn) (b 63 (l (q (a x8Q jV1))) (l (q (a JfW jVt)))))) (b 67 (b 65 (l (q (a (v 0) jV5))) (b 66 (l (q (a jVj jV3))) (l yPj))) (b 69 (b 68 (l (o JkY V3s)) Jn9) (b 70 (l (q V3n)) (l (q V3o)))))) (b 78 (b 74 (b 72 (l (q (a (a (a (a (a (v 6) jV4) JgB) jVE) jVB) JgP))) (b 73 (l (q (a (a (a (a (a jVQ jV0) Jgu) (v 5)) jVD) JgZ))) (l (q (a (a (a (a (a (v 9) jV4) jVi) Jgg) jVB) (v 4)))))) (b 76 (b 75 yL5 (l yX0)) (b 77 yWQ yL6))) (b 81 (b 79 yL7 (b 80 yL8 (l (q yPk)))) (b 83 (b 82 (l yPl) (l yPm)) (b 84 (l (o (q (a (a JQ7 JgB) JmU)) (q (a (a JQ7 JgF) JsH)))) (l (o (q (a (a (a Jgu JkQ) jVe) jVG)) (q (a (a (a jVh JfT) jVl) Jgg))))))))) (b 99 (b 92 (b 88 (b 86 (l (q yEb)) (b 87 (l (q (a (a (a (a (a (a yE2 xed) jVJ) Jgl) jVe) JgC) jVH))) (l (o (q (a (a Jnc jVJ) jVY)) (q (a (a jVT jVG) (v 4))))))) (b 90 (b 89 Jpu JjR) (b 91 yPo (l yFs)))) (b 95 (b 93 (l (o (q (a (a (a (a Jnc jVi) jVJ) jVY) Jgn)) (q (a (a (a (a jVT jVh) jVG) (v 4)) JfT)))) (b 94 (l (o (q jVM) (q Jna))) (l (o (q (a Jki jVZ)) (q (a jVV jVn)))))) (b 97 (b 96 (l (o (q (a Jjd Jlu)) (q (a JYq JjI)))) (l (o (q (a (a (a (a Jkm JfX) jVn) Jg2) (v 4))) (q (a (a (a (a yz2 Jck) jVZ) Jg5) jVY))))) (b 98 (l (o (q (a JoI JgW)) (q (a (v 3) JgF)))) (l (o (q (a (a (a Jo4 jVY) jVe) JfR)) (q (a (a (a jVl (v 4)) (v 1)) Jgg)))))))) (b 106 (b 102 (b 100 (l (o (q (a Vy0 Jg2)) (q (a (a JnV jVK) Jg5)))) (b 101 yPn (l (o (q (a (a (a (a (a (a (a (a (a (a (a JnA jVI) jVy) (v 5)) jVB) jV4) JfW) jVO) jVY) jVq) JiQ) yDa)) (q (a (a (a (a (a (a (a (a (a (a (a jVp jVN) jVa) jVE) jVD) jV0) x8Q) jVb) (v 4)) jVK) JiY) (m (-3) xed))))))) (b 104 (b 103 (l (o (q (a (a (a (a (a (a yCa jVK) jVB) jV4) jVJ) jVo) jVP)) (q (a (a (a (a (a (a Jrh jVq) jVD) jV0) jVG) jVM) (v 3))))) (l (o (q (a (a (a (a jV2 Jg9) jVJ) jVo) jVP)) (q (a (a (a Jge jVG) jVM) (v 3)))))) (b 105 (l (o (q (a (a (a (a (a (a (a (a jVj jVE) jVJ) jVl) xed) JkQ) jVo) Jgy) jVK)) (q (a (a (a (a (a (a (a (a JsJ (v 5)) jVG) jVS) JfV) JmU) jVM) JgJ) jVq)))) (l (o (q (a (a (a (a (a (a (a Jlo jVN) xmJ) Jar) Jgo) jVJ) Jgd) jVr)) (q (a (a (a (a (a (a (a jVR jVI) Jap) JfS) Jgq) jVG) Jgt) jVc))))))) (b 110 (b 108 (b 107 (l (o (q (a (a (v 3) jVl) jVq)) (q (a (a JoI jVS) jVK)))) (l (o (q (a (a (a (a (a (a (a (a (a yxH jVN) jVn) jVk) jV4) jVJ) jVl) jVr) jVo) jVK)) (q (a (a (a (a (a (a (a (a (a Jap jVI) jVZ) jVL) jV0) jVG) jVS) jVc) jVM) jVq))))) (b 109 (l (o (q (a (a (a (a (a (a (a (a (a (a JgP JgG) Jjg) JfS) jVg) jVP) jVG) jVS) (v 0)) (v 7)) Jlu)) (q (a (a (a (a (a (a (a (a (a (a (a jV2 JgZ) JgC) Jlk) Jar) jVT) (v 3)) jVJ) jVl) jVj) jVF) JjI)))) (l (o (q (a jVN (v 3))) (q (a Jn6 jVP)))))) (b 112 (b 111 (l (o (q (a (a (a (a jVf Jap) (v 3)) jVB) jVZ)) (q (a (a (a (a Jn7 xmJ) jVP) jVD) jVn)))) (l (o (q (a (a (a (a (a (a jVU yEg) xmJ) jVD) Jgo) jVJ) jVr)) (q (a (a (a (a (a (a Jnd yEf) Jap) jVB) Jgq) jVG) jVc))))) (b 113 (l (o (q (a (a (a (a (a (a (a (a JnA Jap) jVB) jVg) jV4) jVh) jVS) jVM) jVr)) (q (a (a (a (a (a (a (a (a jVp xmJ) jVD) jVT) jV0) jVi) jVl) jVo) jVc)))) (l (o (q (a (a (a (a (a (a (a JnA Jap) jVB) jV4) jVh) jVS) jVM) jVr)) (q (a (a (a (a (a (a (a jVp xmJ) jVD) jV0) jVi) jVl) jVo) jVc)))))))))))
private def aD:=tree85 d (fun i=>[Jt,Ju,Jv,Jw,Jx,Jy,Jz,J0,J1,J2,J3,J4,J5,J6,J7,J8,J9,JAA,JAB].getD i Jt) (fun i=>[((fun t=>jU (t%268435456) (t >>> 28))),(uIU),(uSL),(uMA),(uCS),(uC3),(uSD),(uU9),(uDL),(uCi),(uBz),(uDt),(uSZ),(uF1),(uAV),(uDo),(uY7),(uOt),(uCz),(uH2),(uAD),(uAe),(uSn),(uMR),(uFW),(uGX),(uYV),(uBI),(uAt),(uCB),(uBi),(uAz),(uU),(uAZ),(uW),(uP6)].getD i ((fun t=>jU (t%268435456) (t >>> 28)))) ((fun t=>jU (t%268435456) (t >>> 28))) 7 5 6
private theorem bo {c:Context} (h:known c (follow uAWI.get 87 false)):False:=
 Gap74.udp (d 23 (d 4 (d 88 Jt (d 90 Ju (jU 4264716 0x3387c1a0fd65078929fd41))) (d 88 Jt (d 89 Jv (d 90 (d 58 (aD (n75 ["S(\\%$UJy1_63<UE,]dax","imX\\T#_\\x?tR?;h8oz(C","Jx>pVkD.PT6Y8'L;NW_7",".<'mqI0L?<cnF1s7roP.","tC3:iUq2KkneJ}\\CP|8|","Ph(O)Fa5lji>)F.Pmr3h","NFxvxoh]>|rlGv`IW4{]","e&[1U1$n>Zg}Ohr;r|'N","$|:_xn?xpRdQs6D35Rv@","G#y[ytE3(nn$dn[%`g*b","pg>|,~.W2XZ_sO1C4k~V",":wM/>UzcA({$28{9M:D{","CZHqy1F&\\F)W|O'x<j,i","6'K.8K62gZAGbyG_fw%8","[w}QB}so#}eQK(FxNy)V","(ToqN_<.bQSr>\\WqLwfe","&RMq^Us$dL6x;K^`iR5D","h,p|)~S.hup+<3n}luxY","J<<gh"])) (aD (n75 [",~[0$Tl[1Vrra*@y)+KD","XxSt8^iQ)(NPsTeYzuq[","F~ho/v8nYyi<X#8s@7x:","Fv?X76Ugu&=P*1*6{)'/",",qp's7f~Vt|>K&>&Qd[K",".<5\\cXNa]*Y$D\\x)_dB]","JRlo.7Lr5PO79U<'5GgI","3ELbSWNl>Q}vNlHp3tae","UDR}7:bJHb`%S18d7S+X","Ey#edw[y_0*ua5iNVILw","f'A=yqU~Kl5=:SkS,}hs","Zj`?#pWrzVZ\\mhMi/[e0","YD=vhTBEV.Eu44<cr9E2","N>QIEKlKeZZmPcMLa~HZ","3bA&2NbW(oM+LX0_\\FEc","V4uV~058P0Ita)xs\\7u&","/U$EO1cRRM3]7+09VlIC","Lm629KOAi}{+U9'3jIY)","5FN5^X&S%S&WGN{Jn`~J","5/8Uj@^`XnvnfT+7]p_3",";_wc1wh[~{n.6b=7zrt8","s,RPoAqsUG,pti`+7s42","t*SU|&S<RJE[<]n9<.jM",")'(b'INusIxB[Vn+ae+9","48PolV(r[XeiU5h[Yw%B","+)RI&J@ynGesVP6)[V(d","8]:m~ov*jQ?WHOJ_7Aw%","Gul)sI>98xITDWQd*NTb","A6kI`CHX=:YG6Q@:Q`*k","nEdX]SB94A'e|W'C4ILa","RT<M&aI0DxV6U3r`/AZ6","0(HDCYN9ro4|&zcspF$y","uiSpX+c|uW<~dX'T+Ax?","QljrFt&j)[+%ajX<h_&h","mnadfxL1Lx?*C^v_>O+8","#I_7u)eAtz]]~S6u_3QH","X^8pwIZ/nQP#A[7mH69,","P`{b#[~=8WSw(3HgJ71&","L@65AF7kS4y/Xp(394^t",";%P5lcYM+v\\ESujr3<G8","4Atm)9h=T&HjDt@/l2CT","f2&[q>Wledh#PwLwoyoW","*23Ad0<Om:YJ%;S@i(|'","_urZ\\{n=%2|m4a3FpZd=","#.BQRTk_,H':%Dm4<cwA","_/z\\[U4`P"]))) (uU 0x814910481231048063))))) (aD (n75 ["$8k~m1o1?$9c>HpotW","xq{&=Nk'w{Zhv]_U{'","G^owRKw9GS*<Ha?8;i","Iw]cd+qo*2G[)0]Ng`","8db`nlmn*Wm`kF.fl=","dINV4X8{$^byF"]))) h (by decide +kernel)
private def al:=tree85 d (fun i=>[JAA,Jt,JAC,J2,JAD,JAE,JAF,Jy,Ju,JAG,JAH,JAI,JAJ,Jv,J8,J5,J6,JAK,JAM,JAN,JAO,JAB,JAP].getD i JAA) (fun i=>[((fun t=>jU (t%268435456) (t >>> 28))),(uG0),(uBj),(uFS),(uGu),(uF),(uBi),(uEO),(uYe),(uEA),(uIe),(uDt),(uA8),(uBb),(uFX),(uHk),(uBh),(uAe),(uTG),(uIr),(uZw),(ua0),(uIt),(uaF),(uAG),(uBq),(uDs),(uSs),(uOU),(uV5),(uKv),(uFG),(uG2),(uYh),(uGn),(uF7),(uAu),(uE1),(uCj),(uGm),(uB3),(uS2),(uFf),(uHr),(uE3),(uSW),(uCA),(uVA),(uE9),(uBT),(uA4),(uaM),(uF4),(uGq),(uUr),(uEM),(uCC),(uJp),(uI),(uQv),(uYT),(uCW),(uDA),(uWF)].getD i ((fun t=>jU (t%268435456) (t >>> 28)))) ((fun t=>jU (t%268435456) (t >>> 28))) 7 5 6
private theorem bq {c:Context} (h:known c (follow (follow uAWI.get 87 true) 76 false)):False:=
 Gap74.udp (d 97 JAA (d 74 (d 96 (al (n75 ["+;#C(kHjC$TJVdakVS*j","=kjZ>:ACk7'P*2#G9^:J","#kTP80RAx%5On^qR4T#o","oKB~xRsL_fZgn3lAJM?b","W|%#*}BJxiL5+6LOP&,P","`E%[+x|dN[/JJN01eP~X","BkgZmu.j@=`I2w/NZot:","ztdU}T<Y~p0%wk|lm3[8","W2Zev~fFw}F*%z75G8$F","be&e%8%u'Fcgv4@=z(2l","b$x7C~oYPaSa+Hr(Y?Z_","X7I1[=lmp:[LPxyjhirJ","aQTavOJNo\\s)r9c9u|wK",":]gsf';Z9`pu(~h47X,$","^b<MYI(B:ny?RKt}+]Uv","C?,Eq?Tm\\;$Nd\\A#|TA4","?({2[7]an>.Hc~WC2P$`","._|W`:SDIG|%MV,HpwNg","6MN"])) (d 20 (al (n75 ["5KT++4O)<r=;c2'C&`Dl","Not`|)cr[yk(<GsVBk<M","}GeI`('[zsuU*f3F8BKn","of%aK(]>m}SfIp_4:Yn;","ATYIh{\\2j1v}]X'l/V,y","XA'{2P3h&.'zt@+:<*\\W","Z=V>I$72tpbAxqima5,L","qzcl]bK(C*q?mPwp{33;","AsbU7.mG#+.V{mLo())&","5yh\\Rt)c:7'9[dO)d3(W","2b4;onoAJ\\{TC:b@/e8#","<[c>]]9G9|FS~qaf$f9[","}S8$D%Ns&rWNvV{C;:&O","@J9Wsa%F`+KGoa)?+V%|","NK[X(=mfgIz`u5a~$vD/","fYMt(.(\\d@]2h8)wnnJV","b,d6nof=%IB04mWt3RNM","g(~NAu8;Ep@]@"])) (al (n75 ["2)uL7u(X\\JqPYTdNmqe|","u1D54{y8dpn,?A.R,nE=","B*RjhV6jAx<aYb*xBj*+","jpmMa^)TD>X>#HC&v42<","HPMxE6ve0t/d<oQc@AlS","y^vwP^/(ql|us][|'B4E","+|usVf0BV>GY/>;&@npB","QTgZe0i6WhE)VCDr%#e'","kTm;pjT/2bToS.5r6<HG","u{VR@K\\,($/\\(3O$(?6+","~'#i9}d?,_6Fc>OA~$]O","F9.X\\MsPUSSlYn?CI#^?","P]8msJ?x9]_d/.h,Ms:F","v=x>W+.E#g?O;m$Eg&)C","c&F0F&LL{8%AZS.G&B+H","Z{U0'MpDq0g+(\\h5m8Y6","f?x8C#Q@OZML;[3#L?5+","C$4/Z_,JDY]8LG|mRH%c","I]*R#U045),Wcj/I:mBi","VEdqV^X5A>HmxlplMehs","jt:Yvj|HTY;cF107aiA6","mgB'.VL4k1OzO$eJ]^Kk","Pl72/u+[=`{6x$=N,0Q~","4V4AoAX}6r\\l<?=t3Upy","5LadD{uU%mvz~a6dH8cT","ycADQ6Z(%[pij+o@whpi","w>@CR$0.g%40VC|#=4[`","R/BJAjO4hWw?mAzWC5jZ","5_,1>TeXjfinkU<<2t`+","+ImrV?5t<172?1Z`d~I>","?sSQpA)De4?v=D_VTh#v","FoIjl9B$vkeGvqW734wH","c|g=zQXQ=KSgwA5]i;5X",".iTr(@&VAM#hZd/uc85^","*#=Zm%/Aw`Aon(r)t'II","[8Kld6y5<;kAC&Bh?w[>","BCE^rLQX\\*E^.hEfa5yx","UgbeS6Fp24H9s&uc/;2.","3SvxvRwS3<]1nUfyc_U'","|4u};PoSU?6{GQ_2$}c6","*wA^{x>h(H;dZ~}B/V;q","zxmAe$V#2=;RL[b(Hspv","k]dhrj%Id<rnSHWa~jc;","{q$#ty.u\\Tu>/LjcU.sk","6G\\c2;ky2^|RRMt8@^,e","SZsv7qFw5&PFEf9Pps.*",",ky(PPfdw?]4G+q%2z[o","R_ilpAI3a?m/JrY/>h(%","aTb4r(kP6r\\b8`IK#t;n","APgoI6AHuR$q{GdtUV/'","RZv>`K/JO}(85Gv`oCa7","m0tPwS]W~q7YJpLH^\\|'","%~W[mRgq)O.SR/9WY2v$","%\\x;R#%IAF:7tMhiD,)y","JZ72mFYd[?v74DpuIb|&","BT_0%3Nrl$'Zh5QU_wdd","Pcb>0c8+UjX<rTGQc~@v","04u]AH'5GZ=?V8C|1jZm","r,7>c*N\\_P53%wPev1@j","ADQuxg\\VtyGk:7,h[6Hd","[gm`hiiaEU0|@Jlq\\&Dj","`Ec[IG};b<2g%f>_\\CrD","yt&^fkt=2F\\N?DyeF$nP","lvy(_FVvXXni'_i*t~G9","u)+H&fBd&Ib|D,dq^($)","Wj~exInZA;i{I?JfQfs6","|Fb\\j0`9b&8@@Z|O~dJP","D:[5>DXewf&Ql%\\h<l("])))) (d 59 (al (n75 ["uI9R>woiNu){1OC.L","Aaj/gPVeAlDf?brLD","'BE5n+*XJH25ieZDO","fr/CuKL*}x,CB`RKp","=SHb;e\\0%hL::A.**","I^tWqe9,wDn&#X'Iw"])) (d 100 JAD (d 88 Jt (d 19 (al (n75 ["CJAlVN:fgVB,La6^j{CL","%*N]\\&=k7v?n3ZYp??D5","@,77||1=~J5VNYH$j:nD","l\\Kc>@3>K3:ch>7q@I1l","<bEZ$}(+/{8=pOqwDI#]","(fmcDMIz]YZ~Q_K1IQex","XA#.uT~40U$WR\\Y4QM,1","hxizP[gSYYz2lOb?aS7`","7t<}9|>[;>2;h_neWPY,","[;tS~E}]6;1$fD&J$B4g","V`ho`]WVvMu:=^0b/5eC","J1e=U^}3M52gu</k0<js","pWTgW,J],[[:1`%_Ya8i","|wr8;@J\\>gS5V9qghZwx","=nZFb'LYuA5%`Oxc\\Y+k","1fhCo0RpPP*^8gxn\\uAW","B`~donFdpuC_2^DH_hDm","Eo;KVT=mxV0^\\=m>?k;)","9[h8R{2s5K|C7xOC&L0D","Z3DEQr;qhQI(5{l$%|Z5","OAbKT~obCOlRSCFxLPir","=>RU}Te2Rg2pLX`1J&w.","l(d6M%4Zq)Y\\V\\h2}_^i","SQ7mv0\\`bGdB?Z9#A9/(","~j]^zkxr564#l0Aa%OND","NmM_c?GngWx\\v~_U1]%E","A&9blXl>VFzd.an?Hbc(","Eeb}6dXW8;RC/gJuS~b%","NaowlM)B^sNE/v20BaR?",":[w|Dvyq.+e}YFqTNj{X","\\,7b(Y<d){Ff7H:xXl+l","SqD_I4lt(/9%M(W8u]U%","}gcq~@w@Fhq?NE6[@YLS","FYX9%zd,6mugkT.R&8$=","><To&y:I*aUym'3wwOV}","~d*7='K8xLF_Y,GGzjvu","}|<lRiJ\\ox(40bs/MH{G","fd/mUQ92T>EK<63#xX@]","T1B16P6LE|+]bx{>ZQS\\","tF0t]x~vVM0g@OFFD[v?","~8zNvHHomKdX`t&UV]zQ","O)7]+pvwV*WM14a8cZ8)","j/K8Kes'=)R&RaL1(:Z>","vpdz;e,a#CJ[IrKu^HuK","xu4B}^(]8F;T\\84l}LCG","bf_5ZQfe5(G]@HVK,#:$","y\\Rm'A)G6Mdg(d.Pzl]5","/'/#ThXc_WPzp$ER<NVt","cItn~?N)rU>B]`$SC4N:","]>)SB]^$n@<r\\a%5NTK=","|$A?+|*MX`At&I[\\P=|*","&U4NMvWzi0tvP@P[K$X2","XfyO8W:["])) (al (n75 ["HQlv2b<PQQxsid\\rV@M(","K.=/9=zCsZTH(g2Z*<B{","Hj.?|XtNxhY7ltHqd)zk","+#>p+K$V]~4\\0`wyH'D0","BSCaQ'[RFC/[Rf`=/M[a","^PZ;^,wc:<jz\\;Taq7.t","xjyqh?5Gu/ym=vJk>4kh","]{D@I[E^>YThpc_}<+Hi","b[L}4LQKG/i7cE^l:gE}","gB>1HoKrAB],f;yRIkKo","zhjN(*W:.>_m6#h%HGM(","S'Qx76;Huc*fYd.J<bUt","t>JjS7rL0yc?IF4fwc1z","l2+dIpyOG]\\m^\\IDxvR}","V<icS0_KW_,9+|7QfZ;0",">Im~0Z%7~DCbg0:cH|L'","Z8Mqi{B/Js&:FqqfFODQ","1%]3h1o:bzSPmD/Tx&y5","8R8)u/NCE2Q&e|ao{HKY","*G9+sGYp=b/LN^^D&.J[","eMgf=A\\xWDl&l5Sl]d[r","wkCXf9j|Q`p"])))))))) h (by decide +kernel)
private def a7:=tree85 d (fun i=>[JAD,Jt,J2,JAE,JAC,JAF,JAG,JAA,Jy,JAQ,Jw,JAI,J5,Jv,JAR,JAS,J6,JAT,JAU,JAV,JAW,JAB,Ju,JAX,JAN,JAL,JAY,J9,JAO,JAJ,JAZ,bL,J7,bM,bN,bO,bP].getD i JAD) (fun i=>[(uEP),(uGq),((fun t=>jU (t%268435456) (t >>> 28))),(uSy),(uHp),(s 4 10 18),(uAC),(uCc),(uU),(uDt),(uZc),(uTM),(uK),(uGE),(uPs),(uD1),(uBi),(uXK),(uMa),(uIb),(s 5 7 13),(uWY),(uGw),(uFX),(uDv),(uVC),(uMg),(uHu),(uAe),(uBs),(uIv),(uEi),(uYT),(uIy),(uQh),(uMX),(uS3),(uHy),(uAz),(uAD),(uON),(uCH),(uA3),(uGp),(uE9),(s 5 14 18),(uIu),(uEU),(uBp),(uDO),(uMJ),(uR),(uAA),(uHW),(uVe),(uBg),(uDX),(uHn),(uU2),(uFS),(uHi),(uOw),(uNB),(uFe),(uW0),(uJn),(uIi),(uOB),(uQl),(uZx),(uOS),(uUh),(uIk),(uIX),(uJb),(uCK),(s 5 7 16),(uKr),(uMc),(uHk),(uQP),(uSx),(uWF),(uA9),(uCR),(uTV),(uP5),(uEM),(uAu),(uDN),(uCj),(uG2),(uS2),(uK4),(uES),(uIg),(uF8),(uKA),(uDg),(uJX),(uCW),(uCB),(uBI),(uP6),(uDq),(uQG),(uAj),(uD5),(uBW),(uMR),(uCr),(uOJ),(uGo),(uHO),(uWl),(uGQ),(uDZ),(uAZ),(uEe),(uEY),(uJx),(uOo),(uJz),(uA5),(uD3),(uXO),(uNE),(uFD),(uOg),(uAV),(uKl),(uPo),(uEl),(uJ6),(s 4 12 28),(uFg),(uAv),(uUt),(uG5),(uRP),(uF3),(uE0),(uE3),(uZ3),(uCS),(uD0),(uIm),(uGR),(uIR),(uOU),(uN4),(uV6),(uSH),(s 4 11 27),(uSM),(uVY),(uAd),(uHw),(uNz),(uMI),(uF),(uAL),(uMp),(uQu),(uC1),(uC5),(uE2),(uCJ),(uGN),(uCI),(uAS),(uLB),(uAt),(uFx),(uTC),(uHM),(uIE),(uLX),(uaO),(uBA),(uDR),(uNr)].getD i (uEP)) (uEP) 7 6 8
private theorem bt {c:Context} (h:known c (follow (follow uAWI.get 87 true) 76 true)):False:=
 Gap74.udp (d 58 (a7 0x191741b60120a0207) (d 88 Jt (d 108 (d 17 (a7 (n75 ["*LX^`(\\1j*;L1).H+}>u","f2ODE{p,.)o>)/O]9V^v","l]XIfa)1?4>NiYso69o{","t)3`{LzKRq>NBszEgaIm","DIHZXK.?[c|$Z+`Yq;yK","oWqfH$%/F'gM.mw;xMDX","q1#*V'uB)PL[E5*2|Y,&","@&)9X.<uYYaJtGU7vKvy","OX@?2?Zs%RX/M)HYi?a1","]d:[?yW@^@]X_\\1'x1^F","T]W~=uE~h:qdaCy=g>BF","Cc7&]iUI<r2tob>8pZS|","uI6'T]fe>hR@draqY/@&","m'Pw}h7MYP:/}l:sqEt5",":;;L'SjzMV"])) (d 99 (d 89 (jU 4229773 0x7a67490f20c0b9cfb39da3) (s 4 10 18 0x22209180e12ccb22e04345cb620c83044162053e2fc11)) (d 97 JAA (d 21 (d 105 (a7 (n75 ["M8d?mupG|\\#P\\ynmKJ%5","CR|Qu,xq#6HgT)bxPodO",".ZdZ{$*Da,Zg)T2hyF~G","X@w&6m%F$uQrz+$z>|c*","5$'+=5/C+X2?)/GE|?i|","D0{|\\wj>ys#q:O9Haw(N","sf@1uUY{tt8E[Q+hv|SL","dHJLe~P{}a<I}T@dz/LO",";N`$UNZVr|'L~aF0DESX","B}K@PES1phMVqqAXXXXU","PA.NL,UT/,<fx%1?+~6W",",`6=(^H9nKO9J~v=[%`U","J8Z&z1`\\SvPY7YC(H/uJ","P{~G~v\\rp@Y_}^ic;`EF","E7SCgrntolVboaM&ujP{","qfjGLPs/1@s'koOh@7X@","sKu1'o`%F5p'/]KJ,#Fy","CP/O*UxPL(p>CFc3dr>5",">=~8@3hB_D2FL+8jSQ^N","5.IKSi0jaYh2,d6,u.p3","5e5RuBqQ9ZP@.:tu]ly&","*Z(?^+kEu)J$JP{pz161","%d'RC'tp~Ke`~SOgGCA:","T_x2)P>CbvHg6z+mqav^","#*&tDyIuKjq_5wa(rVh9","NSBgZyJdhDw"])) (a7 (n75 ["%,Uh=YHra_0.?mS[E>Yl","k)/|VU,jQGc(uG#ShcRc","*wb\\weq_/t1.LL,$GIbO","0_^qP#p.szu8f31`>PD4","l$LO[n~Dq=fF'1S`'@of","Zlj=Tb?sPFcF/(S%7:Y^",",g2/:e+Z*_'RY9F@m5@m","u2X^C{g['J.%8n@DHu$V","#J4r\\wcmeS(mzqOXR\\&}","x{$ZKiQNvP8kt*A/O9k]","F~b>M0pV}vC9c~;^rrm\\","r'')AQ7?G3Gbyay4jc%b","HF_(6ni{&72CE1+lhY>_","[7D`<k'_Qz4e_/;g0$2)","KXJqIEN/UcMnL#Y{NAci","p)Ln8dMRYm*73RA9[6Mh","ol]\\\\os4i6OJ/s_<%YI@","CAp9k$Zstq:[h8D&|igu","PXW>6SJ*=18dh|0BrE|Z","N\\jUiU=:32xw^1E&*$zm","c/JlR~d7D72i^M.NNG,O","0b4YONet@aROzJ2`(P#*","8l0PcLA9n~Y9L<UHm;@T","FWUzInDO:eZ?G~_s{=`q","N.s)R;/N9aST@BR%lS{K","vp6}ErQy)~|T7^U37+Z(","q?E3}JBzj*XJE#g5Zsc&",":wy[I&2u%l|34&`<x\\}N","pLYqt}MB$/YLkcpp#|+F","Bn)UZBuJEl{wv|43)$qz","v2*$I<q9s:LZvY5Zt<#f","[aw4T/[SjS8tEh.rt4E.","g7l(^y(H#xC3I[_8j{d#","LT,nfS4@;'#%^g'==fBx","*5j/|XNMnL3neJz8.bwh","/mij[CVA8T_zch.znsZ;","K&2|I9<e0K0H;xjj8I'g","O\\bn(2iVaKgmB[/RsaUD","4([afk};gq7j`Rg12_}*","DLjvo(7xw=Nl_/1xZmOl","vc]JHWb|}7b*\\1c12^DX","UM.mm:j_Be</4g$I2$c6","%H2D1yBPu,:taQ^{mxnM","juEA,TASWxKa}s1*7.XO","}^V|xT1>Ng`8G:Me6xs(","N']aFuLU<J}=3&+]NGhs","qjzcK,j}k8x>OC>.u=R=","{G&aFE|(1&9fX&,znP#c","\\+o#QalqrmEz8QjTnC^|","HQke?Xh}tbj:^'m_@Kq~","'?{/w0hf,L%{d3SO2jxT","cRRv'xA7k*%SxhI'4F=b","}fV]0nodx_)JCZv2kX(`","$u1d,C1Dn|~;0)J'PYAe","a<q)NnYRfY&gfLeeaOZL","k9mZw{<bv]ZKm{=LR(?S","`ausy?"]))) (a7 (n75 ["7~GKr2?bC&?\\H$55<6HF","TA;1$i1{Gr)WF]'QEby.","G$qo`n,{$V:0)164xKe4","R#*/H<m<$FzCBp0]EKD1","JU7\\.,5Y1U>qdU'M:Ofc","G?{UYT]9&UuReh#/Q+3s","f/X}>nt|muw+_n>rYBq9","Us=PYU,$TA_`ew5/|48\\","ms4'd2%F^wQ}=9g&r@]'","Kwn=W2{Bz+|`%s~SscoU","FWwpC7`%+~GM$G+Yv]sx"])))))) (d 91 Jw (d 103 (a7 (n75 ["xVKz$7\\~P|_MeibkhY`:","|kC)~#_S,NVl*=^T;b5<",":,qx#8:2l?`^@Ps8v@=C","^{o,0)snQ/\\%_gjLu;a.","9.%N:k^Hn}Igi%kRyX'i","#twf;*tUg@J5}7KD''6|","p:&00dq.L|{j?U3V|K??","iMGcdZ1>$M(@SZ{WCT:=","II?S8..8a@22FQRs3:@$","vfs+%Q/G^e,yl&K%eOP\\","8{qnd\\o}`G[|>P4481q[","`%AH&B#wWtA+M,~D+}4m","a5>|2||C_fO%AeM#6jhQ","%36>=|@RLPXqK3Wj`i~r","*_R8g+x:P#g4$_K4(e2H","E[LPfc;;?AGHu2,8lB*Z","~M%umBgW&?Dw%9CEFw90","SL]A"])) (d 111 (a7 (n75 ["y',p:3lv*8v|/bx?${&","&n=N5ek|ijbbsUZ0%=v","k,DS#F>;+s.vbz)|82J",")8l*V|Z.Us@]WG[9H:\\","Odw)~,hDLex{AbuI_("])) (d 94 J5 (d 100 JAD (d 98 (d 22 (d 21 (a7 (n75 ["%(OY>0i2Bfmk{[_gAx)L","0rKx$@qzybJ%D?@U:USg","*i11?(uc|n{^(FYq:Nb$","<6+we.Q~N\\=Kv<zjb2mm","eEhytJk=W$p4WCl~u1qg","+5>w<UJ)MU]c1t_ZPJRX","D%uT|G1k3AcFA)O/Pw^|","QGRgpQ$d(j<G,PRjZ:/Q","d$Orxkb)6Rez1a,PP%+2","bQsgN;F}K|j5EtM]rCD$","4jeS&.)%ZuwtS3Be@*rw","'z:aVDBi+nbCqt+zanal","1g*y<vvrJ._CZWw9A8#:","1W.HersKj[2f@9E#P$L`","K7_0pxwB](h\\nj=oD#XQ","Z(5JX)$D0dYZX>v1&))1","nhu\\+:j#7N6PvFW@gWju","#s5^W(fV_?U(@</%ORZG","_(,5Ea3Lzwe;a&jW\\q+<","Z9$[ym'_)tk1HeE\\`Tfz","0>Ei^Ay'Tp.Fg;+nF5#H","7/%M=2R`R5`gEJiHo+Ys","oZxfG)SO<U31ptF@L.@'","fmxHZY{(v^'o{trmDfP~","MhMPAj'4nruz9a,?aGp'","D%JNTf*'=tVLw*U~drw}","0}A\\e=$({Aj3:Y[R^vnJ","jh9p~DvaIsHPT?D.]3}l","/q%#S`ucg{PI[EzO$Og:","^@Ri{EZx)Aj7T`,G_g1r","M@yzq~SU[|3S$_P%~h12","y$XXto/:hzl,2%>eKQ;7","japmc6D+?6>f8JHC#,\\_","yOq5;K2wE'|3}.\\Dj0g_","dBhik(gU0aK#L6<9o=/)","7zEZsrDp&Y*STdN/(MLb","?NOSTi{+W+`>tjdD1)M~","2X\\dY)%|aE%,@BE7_[X5","CE%uR{VE,[|*V.uoF&:6","jy*UD\\@<7l=uDs,toqI7","1B<)KI4Ax2ZI|xtPfNX{","sx]dl[]T<('2YF:8hXS[","ZtKXQZqa@qCHT|E[[wk2","0#+xOJ.,`3|C|UHo'l%a","[])G@6d}.edYd&]ke1k)","}EO>z:E}*,&'oi:ivDC%","Ytvr$Wv94Olb\\e5D\\TT~","NH(LL#:u5e>_o~tL6Dhz","sCp);Gh9Hw$qT~^=J'^.","6y$ioa5SMvNW0p(<\\C_2","tQFOOq"])) (d 7 (a7 (n75 ["<BjnUX6K+t5/&WqO[Nj~","d74t_}*i?`d}=,YU2SWT","^Y,As3%Fj4dbY0ybL|`U","){3XbEABHr=vJ+ZA1|T/","/6%FV.XEg`r3lR4;Y8%&","0XmvU7s=PR*3IL?W:3l=","ZXFtj(i.D249(GrLx4be","XSD._FnxTU|u>#|K.x`%",".T]'.75gtjsIs{1fa5'(","^)d3RB:f`J=E}qsMrG6=","Do;Co9*yz&,U_LQSN>S0","YrTDuli(\\n:2k'+(u]ut","D{Y?J,$odPJL=kcJ)a.P",">\\6@lb(85_'O)?ghZu?\\","r`sa?<<62FQB3jAlQ8WU","g>zSSm`du#i)h?&^W_d3","lj\\TQ&x,,[V^Xu~tA@sE","rMKLTZ`v71U*os'OX$@2",":TfzUz8lK%@jlIve[;TZ","b07Y8[z4$uB#4:oKlWGA","0Ru5w~UkB5%pgy;b+%@'","[waSrqGvEpDLwZ][O/N4","zt`b{OHY%^wMG4REk:_O","}eo.2g%7Z%0F$N/kOm1f","mfj@C]$#?cEGQ{?$FJ&i","zR7y[M[FG_)%V\\(qmF|t","IbZE:~i=3`K/:+(G9z@^","7v+qUbFcGya[5HM(K/51","#[mrvUyH9<rFg(Gf:h\\k","Xg#8/|Z=+/0&nGhIw57E","}drBm]+]di{VJ#F\\~e$0","L}fr|v)GaeNw@YZ/*Gz,","_X8H7h]$N'N\\K=yc?$_j","7|4mX~Q<Veyu2C.a[@a=","$*qz>>+KXEubX?\\jcm}L","/]=#eQI?k2<(yt(UKm{6","\\*q&GTz{NG3#e`Nhuhdm","[HIu=US=O+];OTA*B~P(","RgcVa^I:@gWUMJ[GHDaj","g*`,Q)rD>`[Vv>8d\\G@4","d{xWS:gMn0GzjDH~OD8I","]X'#k&WFU4s44c'>edv(","o=[V@C>w`n>P%O{SO:zQ","xcoA7(v=~$6~7Fr5dRAN","yG.vi=LqT_\\4yUS[c|V=","zRu5`@Dx6Y2K.yC8wD:F","QQZ@GZb>Lee]*\\y.Un3G","}qD:]X&%A96nK=*a`6VF","r@)$ne60dHqcTfsRd%40","y&Qhmlg1fA;8[+@sSV%P",".7?`tD7*v<.UphSuiJbJ","dI?`i/SJ95'`=LuY(3,]","eW.WL}aL}N&dx_|qU1?M","iSA"])) (a7 (n75 ["DG:ozZ<q*m;zq7NiPS.{","i`5cG,EMp$.uX0KvUj*z","R_:pU&/WZbj71;%*[eQW","$&qkZqM5LHq6$QvYdNi'","${+NxkHP}={K~;7?;o\\V","cifAOMUD;L_M8BktxHS7",")S.084Px$k>;ic)Irg,8","[2[~(/~j.Ysy<HPDnj.N","CF&^OO,>hXY,uwhH1uK{","#iO&J74bx4AV;,7~l|C/",",K'}>cYDbkgDnZ/hk:zJ","GVo|.[F8KkO_E8CiA9g>","rMK^)~egrxfDdXciBV&M","AfKQaceRY9D(|d?q1h_{","iFzf7@2W2OiC`s.xkZ/&","vVK}/<B*wR\\[bxUuH]$.","_m|M#_M3Sr}O2<J1[2#_","*s~#7hWG`BMRd4m&ioay","DrA\\oDJzh}V$=R8nxn#2",":>fQRho)8/\\]|j7H^Yt.",")\\\\*[38OD:pz\\w(~()Oz","=~W:XjAH:Z_Gx^Gzx5t=","D|j.]|*'D^GgXx}MDTb0","KSTHs&WFfg`zA}Ks0+bb","E[aV7e'SOV+Z_*D.ojHy","wMPL|#fl~'F:R.%?lNz4","b3aV)?DhJWTlte~WA`,)","%ta)>P^jM$hNdCzbt:}P","'CrXGW0(H;/8VSY;GD':","b=#xo_4Eo)*|O95Dhl<0","6T(Ri:K`|BUC9N=?U."])))) (a7 (n75 ["w~/OnihQAX'T#D&yc9+`","p;j,QXNjrNXdjL1JLZL$","@^Fjc/y)N}V}}XlrM4cg","gH#KuG_lUe4~G@e`g'T8","xt5aKi)cFB}c`wQ$qTkr","/?.A4Pr;$#xbsUDd>@o'","y'jy(;SzF*Z)/:=n+B<x","oFwK=\\T\\YjSo3LhHuBHk","B=TvTlJBfecW(4=\\BTgY","(*XVWO8y+O8iQ#Ot3gR}","('7tTMmyoJ$ij_}'NoS0","#~UC#R?cjO%uwn`M8O3Y","9x8=uirPc%wO=q*0jBgx","_W:t@yp&yf%gN'Umz|48","+Ki7lx,sjCgilj*ih'Ga","%KwOznlLXf,)k,*xrmt*","NIwm:k,b#ono_|0oaD+&","t&}hld8s~cyME|Oz:{Hg","(lj8i]P43gXVm&}ZLl[\\","m\\4#jvNC6'{(v{/P:sbS","2.1<,]EQ['lyJWn8.c+\\","ItuRD}pelAqj5Ma?av_`","L`sE*/#[+oT&+Q)3p0Kd","_Hq=|pOr}SAV>zW=;_V|","djJ<Jh^`*C#l]woF;NPj","h6Q$+oyTw0<~ys]Zp:=N","Fp?bCMoIT;8hsoV*312~","b"]))) (d 21 (d 74 (d 20 Jy (d 15 (a7 (n75 ["Ax&}5)QI90)<t&kJHd>.","lC*g+a2}qrg_mS5t|K^Q","1P>_)E,LUXqy#My;iO9L","s'r.])eK(4$HGahrB9rc","|Kzk%^1lJosWV`O>f9l\\",",7MP|_0a?iIIiY[sCaG1","1Qtsb`h:l(A>TU&*6o\\}","]bJnDRifYDe~oa%I~ER$","GF.kvwcbKkx.%aurMidb","Jat%<sdr[)$]K<m?yjch","@MdV>wuVV$W52.HG]4<%","Z08FrM{6g4Ae7ySc5vSV","]8e*}hqTg?x%V=/"])) (a7 (n75 ["%S43^K4P>9i_]wcSwqbB","ZooPUwS?h_<5}dJU[b@l","bgAR\\nf[vYI9A|$aIP.F","q_f=.LyWo5[X4dKgrdDj","zWR4oGJ_|U1MG2>uyu5w","Jszz48G5oTFZ]8qh9s0x","|NaR{g8od?1p2ql%0>^`","e+#.#Xx>H+0AjD/)5X>$",")VI`;U8q724y{yTA4W_^","&17\\aj6}T5G5piY9wnTZ","E^:$2odLBzX+YOrWbU<o","RB5WVH4__v*>p:S)BY{5","#%QLgxHfY9C3miak|Q>T","}v.HOR\\_yqR}*9`fjqN1","you^Of:]9ituiAHE;,T3",")Q++gL#v[7AJ~wtH6sO/","f<:07p&)M}J[\\E},\\#?z","o9]1ZnSY9Lsjnx[W~qt1","kj0Zr2FOH|:]R=RoG8\\|","OAkjNR7^F2&1\\*x>fs@,","J<?{*5jaZy?yyAU*0dh~","yzy0&4Ywj\\nUo88L+=m,","K%Q@/9D)=f2xw@veb(J'","J0T<$kC7q{^e*GbL`_[s","7B2J7m#0jO\\{rOx4]^UO","z2RuxcQOFSoFYRQ.$)I|","`4O_Jl_Omb7Oe#TfFi.k",".8qfmA|JYXO.n1OdmJl|","B9CQ<e)[^ZN&'$IZjV<c","Pk[@pwRNyQmmRnRs9o5&","[\\hEMgLMNd~@25@49qOR","e.[?J.mqY<g_Qq9n3~3,","P2t5\\0^D+/hJs:]w&*c1","2j'?WN}Yt]=tW2PwZeo/","Q_v;y\\R&TnW|ZQq5Rk{;",":YS0Y&G*nUrhuvRV/{?Q","t/P;o@S8eryIud>b/35M","x;^ZPCE7:_J800S,Swka","Q6\\6*q`j=w1I@@SxP%mD","^v.[tcdC4U|8C5pG8AgO","G./#|Y2/D|KY%M<,da^j","5:mX7.'6sno],0V+N&6c","413c>~pg/1@U;iqH_v1W","[u@.|RzSB`fQY)@nS~wU","\\47]_yEFVyB+f~fX_RT]","Dp6af6kS&m6t~9</)uOX","x3G7vK{SHeHcett.=Pqu","}T\\tfcOLK(e+T15`B*p*","t@v*$Uc*N/L1ue<%rH\\%","(E`$z#k\\\\7ap$F$buMK1","j'nK_0iPiZ(5iDtC?H55","pndc,{O>R#G=XZN:b:xq","VEGa3nHP/Bn\\6pU\\D^fx","*QmKfW|/E<IUU#tA4bD,","zQ(1Qf3J9|pHJ*k7Mp0:","Y+WH1;PD1.cWe4_)Uen&","*mzLpwAaR27eoWoG;dt:","m=w$O=?6/Cc%^xRvs*7@","`&JYAXR(R]*{@95_C#|?",":z8R&P0LR>D/b)aY^%)q","o+CDu/7H8jf]ZMC/umd~",";EB~XX|nyXbHKN7E.nE|","i:/^;Wv0]6wbjjuK7T/%","C=;8t0CAvfCrV1}Xh&y4","vAl7<~5C&b<oFB@);dD0","TT2{RhWQndQ)d2#Vr^*z",">4ag_d8x(6R.FSQ;:wP^","tWW`vrfjdlKX>0[ka<{X","N$`8O#IhogyR?eno6/uj","78RBMRR`q{ZWFF9v(0BW",";,0q_|<%Zk7y\\MO>,r%t","C](aOePIE*<==Fu6V?EZ","g10>V`24Wl8\\NgP{Q,SQ","3_$Jy&BUNb,3FI\\6w8ih","un5'6<u'TFXwh]y=J#'W","K(}W}'cJN@0x$(<B8^_A",".4ADD5zV:i?ibl:p9J:<","cy0MQ}l`_L+;tp.&sd}{","j]u:[P1Wlgd0X@(wU+0_","dO){?.h4bY14%/0B2uuT","{N],vw4J'HmxFB>R%~lh","nP$Kv9~#V{.dP4{diZlX","C3M:N>x<n>&P#D)Ivq~E","&TY<yCM8MWN;%KVV~w:7","u5BG'x6z^}y\\2c7/MC'7","9+]GaI&%QQ'6tmGApIwh","Q$J>*E}a<FT:n2O{GF,:","U1A7\\WD8F\\"])))) (d 77 (a7 (n75 ["q*9,723]xT=8jxTTW5(k","|keOft_?Z2[V$%>iP~38","ZNg2YK^09C.'wxIXkQ15","q?bZ;>539mruT[X}UZq>","x%\\ydp%)\\S3JSU8I|tSt","ZM5QM/=he)&KC?H6gRnI","73mV2YP5IA=TP1p:]FGO","JBU_HyFf~=mTpHrqoV>T","\\W4ep\\+(YFH;gs\\;'6@u","A9BrV\\W2|4;L]L*QlmHD","jj02Wq9U:yJ`UtajwiPN","T]M&0#2)\\cT)]xDG\\V4y","*~Qlitr>_`DLj>+Pd&yC","4<s*L]qSbP&~YIq?\\}3X","FGJGT84QMgmFEBPW2Mfj","8TYJHa/9=Tp,8J[XGU<H","Qm<6|ipa5|`l[ww=F:`N","&bZESRsy^vI@clf07M*:","|P886@3:b(fxn,%GgnI:","9,oR|c'I72$v#@%'vTem","EyUXsuv)<+yY+D?]c'y1","A)dPWa'l*ki[^HOsEZO~","|&j[[G9w\\|gN+>_Fe8L0","9^Nn2oq^Dt&XRKM|*urL","5xd}lX]XUmDe#Z`rRgZq","zelF+sII8LB{A8$PSdaS","&~JL2k92d@MssHZlvnL}","6|PL8[MRIS~KV<U`E~D&","@*44Lf$Y;e#kPdk+('fS","fko#d:"])) (d 12 (a7 (n75 ["&n.)WwfKa,Q*X:+x[<9;","a#z4S6o6O%B|v^GKQ@)z","@P+9OC:Wh9fFx{uhY,D^","1Wu5Ly.M6PX&8=V|OwLh","4l5b@~4dq8~%y[|F}Z.M","M).,_F8_R{KIy6,~{B@&","ms+VwEz_jK)b*F&oFCRR","7`o{&Pl1e#+#9RtnUhCQ","nr3yvYu]5u,]u_5kKZG/","jnP8AVA$ICHbdX=RDa$:","z`SXNeMMJddvqn;Jci&W","UTu9C.*s_\\KlG<)^_z7C","4V.nE~4\\#@lgDtX,Q<CG","T7B4lC*=h_xzk%7K*}oR","E[tdA|y@rSCh<G],A%>z","bQw[ftPj_:TZU_uO1z4k","JJ0+d4dylNh;xoq3B*_g","Z*Ks<nQ.16vIM]%9,L%6","GNP77ar]./fyLWrgthvl","0t(y~WhS^[Uz~;Tp)v}+","eLtHMbW'&g{hU]6NwCh<","kuP(]ShzH1q,l$]\\phUI","#ajATU`Na`82WX*&3aFx","/J3}#CZ:]IY1VH)w~zsR","#V73^s>,[3_y4e;wFv&)","FP7bm,TQ~*I]IMLg5`77",":Iil/h5*ll(yVvjD^7Jp","2Dr86VSJPsD$TqrGm,>w","oHO]1^OQthehu\\]#cLLP","^epzgm`|)%X%&R0E>XEI","3_(>AuLQ&7%4)#]9JNtm","e4'/F=.0$Uih#t_XgzWV","vtOZ#PdWac0Tbut&JjcD","EM1;EG&L&o?tg(HBChoX","C>f`aX*3,#1pdvE9UF&+","h;+A5$IZE'bA}9ORDKa$","EN+q3TY3g3*vrAIw>7o?","oTtM#%gIR'XGRV\\GX[Tr","\\2RMyOx.86cmhvv4a5#>","1kJ7:5>IMeB`p`?;hO{*","ei?<o>?)'qI^<cOW<^Y]","vhV%DDSrUp@C[Vp@@YA"])) (a7 (n75 ["T52v&=U&K$\\i]RRnwvai","&s%5QDj:dYq]+^H{|>h\\","y1xV3,y+l)7f,l2i)^VQ","up9&O?0P;3d9^CE`oAep","sUjLcgQ_\\E3V<5OGelo2","(~vtl@LfXYEOw$PXbfhR","7YW*jj6CThwD7.<q(a'v","91O$;P<'$(1C%*u_BHqF","e'y\\qu;ztK6DgT`r2OX#","jJ*FOS7r3eCe7#rzS>#)","=xlT::7v@Ugi3?YATawd","qL+RDb1qqo=hWM\\.J}\\)","AMAk'}nc;O\\Thw5{q+o>","5Tw\\TL={xeW]}z8XnD}$","C&.jkhmD9UtuS07lL`v6","VIs=G`#>y@('sw<`X)\\3","YnTqDt*nqs@veayz|71i","Ebz8`JXchL<8]nfZO&]2","WW^:m/t~ck$x_(.^0Gau","AO=n;NHAsi2g~]x~]UmR","5l%5^Lgaso>lEa&//GY%","Ax)7$xNZ_mGRQqvmc[@E","u>7kGjxGAor]E[,~(&*=","rC:l;9+a#yCpB)KR~m(B","XXdVoL`_?9ff'R?RPEGz",")I2$})D6Ohnv8^uw6AQA","%$+K$=)8g%pV;wGdjXE5","B|IJ.bq~z&ZYiw7kNpHv","7Q/F7)G~<QDY>ho1f4=B","YV$jS2SiV`4S1Z3L%q6B","Hqu_#%.FR(YBjOGqI[c&","~}Jsw[2Y2bZ|&vaIS$p*","%e0Mq[EQhM{m=gd]OV0o","9klksZ>6O*:Evq*_HPLE","s%Fdf$jqR,(19yShf;7y","C`..N)wTq|yh/mbJo2]I","Jf4TLQA+eLx7>5s\\:1;Q","13^R.v`sD,;{k3G&=^L_","eunbELudS8\\M~\\VY4Ez\\","]X%|AH[M<O~x;[@\\+j]]","a|7y1Ww|.6.H2&q|w/0;","XqBY{K9f(^sv$OkV~1^K","/El@JO$pWTG)W}%=uk]k","_o9ayg[|(/K6d%n37y(5","d87L6w&FSo;kN'#\\<N\\m","CiJule'Dg#zSNeLH3C1i","d.<J<}+OKY{2hwUg#tUO","ack,m_%cOiQ/vf6Rs94\\",".Kip?a3/%l0Mrh}u^)q{","8BM|?tIC&*=jRW{v,I+F","kDodWBvna)zDAXEEgI_=","vT$L,FRGltE{5V8Gz_/I","td^2KU'9?T</<WWAEA#F"]))))) (a7 (n75 ["%Eo{SwcblKw3=Vq~)M4r","{q|VPg*c0$4,LOyaFun)","(sK:_w]lAMuKD,ZR)d'M","'ugpE+r8oRg8^r$5^Io^","hqP\\(>xeE5l)A8hGAcBy","HumPLET4{?Zmhx@/QQYT","U8dey8pTP7$zc#AcxIcD","*2KIQYg|ARwe@$@TbA'$","APGYSNOh\\w1\\h<,\\*SZ.","OztTvl>6VRIHot)DTk8c","Y65*|+JqvSB3>|]X.c`7","Is*J|r{w_yWK8;wGe9U+","NS+6x{6WfOasbbj~T1eZ","=w3zm*[,55gdV9m3HGr\\","@Md.$.tb,c4e:RVwV#K;","`2ygQ:qBMUuJ2g=rCCAG","bS_^4GdMQm>]xmYtPbb2","t{76UWakg~lc.lK2z6RC","f:`S%6>5v~W^fX+mMUES","\\E{AJ8=5+'cd#nP||MG2","|ZI}s&HGI78HfmY(i8FT","q6/hoz$'OTP9NKDL)r\\L","+KJmF^)2t)Vl8@)AdG#+","`(k6Uid.FlE~W<`tKo]I","25z**=WNbZ)L.3D|m7|1","P;s.2.of>f7u')Sk=fQ]","jwzYiB*#<g$7K&`=>4oU","jQoy`_>>e.^Yy;9[u]u~","UJTm((iiay[?%;:}woCv","#+^i8i47QRl@GoK#Gr.h","B[OU<AKKRL*t39DM^{Y("])))))))))))) h (by decide +kernel)
theorem qRE {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39:ℤ}
 (r0:xce x23 x12)
 (r1:x92 x23 x12)
 (r2:x85 x24 x12)
 (r3:J5r x24 x36 x23)
 (r4:J4V x24 x12 x36 x23)
 (r5:0<=x26)
 (r6:xK9 x26 x36 x12 x10)
 (r7:bZx x26 x36 x12 x10)
 (r8:xce x26 x18)
 (r9:x92 x26 x18)
 (r10:J6M x27 x23)
 (r11:J5N x27 x23 x10 x21)
 (r12:J6d x27 x23 x10 x21)
 (r13:x9g x28 x10)
 (r14:x9g x28 x27)
 (di:J54 x28 x10 x27)
 (r16:0<=x29+x20+x5)
 (dN:J4x x29 x39 x4 x20 x5)
 (r18:0<=x30+x0+4*x5)
 (dC:J5y x30 x34 x39 x0 x5)
 (r20:J5d x19 x31)
 (r21:J5n x19 x31)
 (dF:J5d x20 x32)
 (r23:J5n x20 x32)
 (r24:0<=x25)
 (r25:xK9 x25 x36 x12 x21)
 (r26:bZx x25 x36 x12 x21)
 (r27:xce x25 x13)
 (r28:x92 x25 x13)
 (r29:J5w x4 x5 x14)
 (d_:J4B x4 x5 x15)
 (r31:J7J x4 x5 x15)
 (dT:xcH x20 x16)
 (r33:xcH x10 x17)
 (e6:xb9 x10 x17)
 (r35:0<=x10)
 (e5:0<=x21)
 (dU:J4n x10 x21 x33 x37)
 (dW:xAz x10 x21 x33 x37)
 (dB:xcJ x36 x33 x19)
 (r40:x9j x36 x33 x19)
 (r41:0<=x23)
 (dY:x92 x23 x36)
 (r43:x_s x12 x22)
 (r44:0<=x37)
 (dO:xAC x37)
 (dK:0<=x0)
 (r47:0<=1+(-1)*x0)
 (r48:0<=x39)
 (dL:xvq x33 x11 x0)
 (r50:xK7 x33 x11 x0)
 (r51:xcJ x3 x11 x20)
 (r52:x9j x3 x11 x20)
 (dM:J5G x36 x23 x12 x10 x4)
 (r54:x9j x24 x10 x4)
 (r55:xvw x33 x19 x10 x4 x18 x3)
 (dj:x85 x34 x28)
 (r57:xKG x34 x5)
 (dD:J4p x35 x29)
 (r59:J5T x35 x30)
 (dS:0<=x19)
 (r61:0<=x20)
 (e8:x9g x37 x31)
 (r63:x85 x37 x31)
 (dJ:x9g x0 x32)
 (r65:x85 x0 x32)
 (r66:0<=x5+x22)
 (dV:J8Q x19 x23 x10 x3)
 (r68:0<=x38)
 (r69:J4q x7 x22 x10 x4)
 (r70:J4K x7 x22 x10 x4)
 (r71:xKI x6 x33 x19 x5 x10 x4)
 (dk:x_y x6 x33 x19 x5 x10 x4)
 (e7:xKF x9 x33 x19 x38 x10 x4)
 (r74:x_o x7 x8)
 (r75:xAB x7 x8)
 (r76:xgy x6 x9 x8)
 (r77:xgy x8 x6 x9)
 (r78:x85 x11 x1)
 (dp:0<=x1+x11)
 (r80:J8L x19 x4 x13 x1)
 (dQ:J6k x4 x5 x14)
 (r82:0<=(-8)*x15+x2)
 (r83:J7b x1 x11 x19 x39 x20 x38)
 (dX:J8t x19 x39 x1 x11 x20 x38)
 (dP:x92 x20 x16)
 (r86:Ja6 x22 x35 x11 x17 x1 x5 x2)
 (r87:J9N x17 x11 x4)
 (dZ:bZV x17)
 (r89:bZa x16)
 (r90:J5W x17 x4)
 (dH:J4Q x25 x13)
 (r92:(0<= -1+(-1)*x17+(-1)*x19+(-1)*x11+(-1)*x4+(-1)*x39\/0<=x17+x19+x11+x4+x39))
 (r93:J6a x15)
 (r94:J4Q x26 x18)
 (r95:(0<=1+(-1)*x14+3*x15\/0<= -2+x14+(-3)*x15))
 (dA:(0<=1+x23+(-2)*x12+(-1)*x18+2*x15+x4\/0<= -2+(-1)*x23+2*x12+x18+(-2)*x15+(-1)*x4))
 (r97:J5C x3 x20)
 (dI:JaZ x20 x4 x1 x38)
 (r99:(0<=x16+(-1)*x14+2*x15\/0<= -1+(-1)*x16+x14+(-2)*x15))
 (cT:J7w x14 x15)
 (cS:(0<= -1+x24+x12+(-1)*x30+x5+x10+(-1)*x33+(-1)*x37+x22+(-1)*x4+(-1)*x14+4*x15+3*x35\/0<=(-1)*x24+(-1)*x12+x30+(-1)*x5+(-1)*x10+x33+x37+(-1)*x22+x4+x14+(-4)*x15+(-3)*x35))
 (cZ:(0<= -2+x4+x14+x10+(-1)*x33+(-1)*x11+(-1)*x15+(-1)*x3\/0<=1+(-1)*x4+(-1)*x14+(-1)*x10+x33+x11+x15+x3))
 (aA:(0<= -1+2*x14+(-1)*x11+(-1)*x15+(-1)*x3\/0<=(-2)*x14+x11+x15+x3))
 (bI:(0<=(-1)*x0+(-1)*x5+(-1)*x11+(-1)*x20+x35+2*x39+(-1)*x15+(-2)*x23+x14\/0<= -1+x0+x5+x11+x20+(-1)*x35+(-2)*x39+x15+2*x23+(-1)*x14))
 (c_:(0<= -1+x23+(-1)*x12+x36+(-2)*x10+(-2)*x18+(-1)*x11+(-2)*x3+(-1)*x16\/0<=(-1)*x23+x12+(-1)*x36+2*x10+2*x18+x11+2*x3+x16))
 (cW:JfP x3 x20 x14)
 (bG:(0<= -1+x36+(-1)*x12+(-1)*x18+(-1)*x13+(-1)*x33+(-1)*x11+(-1)*x20+(-1)*x16+(-1)*x15+x14\/0<=(-1)*x36+x12+x18+x13+x33+x11+x20+x16+x15+(-1)*x14))
 (bH:(0<=2*x4+2*x5+4*x14+2*x10+(-1)*x17+(-1)*x3+x11+x20+x0+x7+3*x15\/0<= -1+(-2)*x4+(-2)*x5+(-4)*x14+(-2)*x10+x17+x3+(-1)*x11+(-1)*x20+(-1)*x0+(-1)*x7+(-3)*x15))
 (cV:J7i x12 x3)
 (bJ:(0<=x24+(-1)*x36+x3+x10+x18\/0<= -1+(-1)*x24+x36+(-1)*x3+(-1)*x10+(-1)*x18))
 (cU:(0<=x23+(-3)*x12+x36+(-1)*x10+(-2)*x18+(-1)*x11+(-1)*x16\/0<= -1+(-1)*x23+3*x12+(-1)*x36+x10+2*x18+x11+x16))
 (bF:(0<= -1+x24+(-1)*x36+x10+(-1)*x17+(-1)*x33+x19+x20+x15+(-1)*x16\/0<=(-1)*x24+x36+(-1)*x10+x17+x33+(-1)*x19+(-1)*x20+(-1)*x15+x16))
 (bK:(0<= -1+x24+(-1)*x36+x10+(-1)*x33+x19+x20+x15+(-1)*x16\/0<=(-1)*x24+x36+(-1)*x10+x33+(-1)*x19+(-1)*x20+(-1)*x15+x16))
 : False:=by
 have r:present (jYZ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39) uAWI:=⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨di,r16⟩⟩,⟨⟨dN,r18⟩,⟨dC,r20⟩⟩⟩,⟨⟨r21,⟨dF,r23⟩⟩,⟨⟨r24,r25⟩,⟨r26,r27⟩⟩⟩⟩⟩,⟨⟨⟨⟨r28,⟨r29,d_⟩⟩,⟨⟨r31,dT⟩,⟨r33,e6⟩⟩⟩,⟨⟨r35,⟨e5,dU⟩⟩,⟨⟨dW,dB⟩,⟨r40,r41⟩⟩⟩⟩,⟨⟨⟨dY,⟨r43,r44⟩⟩,⟨⟨dO,dK⟩,⟨r47,r48⟩⟩⟩,⟨⟨⟨dL,r50⟩,⟨r51,r52⟩⟩,⟨⟨dM,r54⟩,⟨r55,dj⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r57,⟨dD,r59⟩⟩,⟨⟨dS,r61⟩,⟨e8,r63⟩⟩⟩,⟨⟨dJ,⟨r65,r66⟩⟩,⟨⟨dV,r68⟩,⟨r69,r70⟩⟩⟩⟩,⟨⟨⟨r71,⟨dk,e7⟩⟩,⟨⟨r74,r75⟩,⟨r76,r77⟩⟩⟩,⟨⟨r78,⟨dp,r80⟩⟩,⟨⟨dQ,r82⟩,⟨r83,dX⟩⟩⟩⟩⟩,⟨⟨⟨⟨dP,⟨r86,r87⟩⟩,⟨⟨dZ,r89⟩,⟨r90,dH⟩⟩⟩,⟨⟨r92,⟨r93,r94⟩⟩,⟨⟨r95,dA⟩,⟨r97,dI⟩⟩⟩⟩,⟨⟨⟨r99,⟨cT,cS⟩⟩,⟨⟨cZ,aA⟩,⟨bI,c_⟩⟩⟩,⟨⟨⟨cW,bG⟩,⟨bH,cV⟩⟩,⟨⟨bJ,cU⟩,⟨bF,bK⟩⟩⟩⟩⟩⟩⟩
 exact (bk 87 bo (bk 76 bq bt)) (load r)
private def u5C:RArray Formula:=(b 58 (b 29 (b 14 (b 7 (b 3 yP6 (b 5 (b 4 (l (q (a yMU jVR))) (l (o yDV (q (a (a jVf JfV) jVU))))) (b 6 Jk3 (l (q (a (a (a jVV JfV) jVI) jVB)))))) (b 10 (b 8 (l (o Jjf (q (a (a (a jVs xed) jVN) jVD)))) V3p) (b 12 V3q V3r))) (b 21 (b 17 (b 15 yBf (b 16 (l yP7) (l (q (a (a jVd JfR) (v 4)))))) (b 19 (b 18 (l (q yP8)) (l (o (q (a (a jVw Jgg) jVY)) yP9))) (b 20 (l (q (a (a jVa jV4) (m 4 JfR)))) (l (q yPa))))) (b 25 (b 23 (b 22 (l (o (q (a (a jVy jV0) yMe)) yPb)) (l (o JRC Jic))) (b 24 Jhp (l (q (a (a (a jVv JfV) jVI) jVW))))) (b 27 (b 26 (l (o JhN (q (a (a (a jV9 xed) jVN) jVx)))) yz6) (b 28 yFr (l yPc)))))) (b 43 (b 36 (b 32 (b 30 (l yPd) (b 31 (l yPe) (l (q yEa)))) (b 34 (b 33 yLd yLe) (b 35 yL3 Jia))) (b 39 (b 37 (l (q (a (a yFx Jk0) Jap))) (b 38 (l (q (a (a (a jVD jVx) Jj6) xmJ))) (l (q (a (a xed jV5) JgB))))) (b 41 (b 40 (l (q (a yxN Jgu))) Jh8) (b 42 (l (q yDb)) yPf)))) (b 50 (b 46 (b 44 Jnt (b 45 yz1 JgS)) (b 48 (b 47 Jh6 Jn9) (b 49 (l (q (a (a jV3 xhL) jVj))) (l (q (a (a jV5 xnV) (v 0))))))) (b 54 (b 52 (b 51 (l (q yPg)) (l yPh)) (b 53 (l yPi) (l (q (a (a (a (a (a jV5 jVi) jVB) (v 4)) jVZ) (v 3)))))) (b 56 (b 55 (l (q (a jV0 jVz))) (l yOK)) (b 57 (l (q (a JoM Jin))) (l (o Jo7 (q (a JfY jVd)))))))))) (b 87 (b 72 (b 65 (b 61 (b 59 (l (o Jo7 (q (a JQj jVa)))) (b 60 Jh9 Jhn)) (b 63 (b 62 (l yXz) (l yPj)) (b 64 (l (o JkY V3s)) Jk9))) (b 68 (b 66 (l (q (a (a (a (a Jgx Jgm) jVb) JfS) JiV))) (b 67 (l (q (a (a (a (a (k 4) Jgb) jVO) Jar) Jk7))) (l (q (a (a (a (a (a (v 6) jV5) JgB) jVE) jVB) JgP))))) (b 70 (b 69 (l (q (a (a (a (a (a jVQ jV3) Jgu) (v 5)) jVD) JgZ))) (l (q (a (a (a (a (a (v 9) jV5) jVi) JfW) jVB) (v 4))))) (b 71 (l (q (a (a (a (a (a jVC jV3) jVh) x8Q) jVD) jVY))) yL5)))) (b 79 (b 75 (b 73 Vxb (b 74 (l yX0) yWQ)) (b 77 (b 76 (l Vxc) yL6) (b 78 yL7 yL8))) (b 83 (b 81 (b 80 (l (q yPk)) (l yPl)) (b 82 (l yPm) (l (o (q (a (a JQ7 JgB) JsH)) (q (a (a JQ7 JgF) Jka)))))) (b 85 (b 84 (l (o (q (a (a (a Jgu JY9) jVe) jVG)) (q (a (a (a jVh JfR) jVl) JfW)))) (l (o (q (a (a (a JgW JhD) jVe) jVG)) (q (a (a (a jVS x8Q) jVi) Jgg))))) (b 86 (l (q yEb)) (l (q (a (a (a (a (a (a yE2 x8P) jVJ) Jgl) jVe) JgC) jVH)))))))) (b 101 (b 94 (b 90 (b 88 Jpu (b 89 (l (o (q (a (a jVG jVe) jVM)) (q (a (a JkW (v 1)) jVo)))) (l (o (q jVM) (q Jna))))) (b 92 (b 91 JjR (l (o (q (a ywD jVI)) (q (a ywE jVN))))) (b 93 yPn (l (o (q (a (a (a Jnu jVx) jV3) xmJ)) (q (a (a yFx jV5) Jap))))))) (b 97 (b 95 (l yFs) (b 96 yPo (l (o (q (a (a (a (a (a jVy jVj) JgC) yyv) JfR) jVR)) (q (a (a (a (a (a JYh (v 0)) JgG) JSa) Jgg) jVU)))))) (b 99 (b 98 (l (o (q (a (a jVE JfR) jVR)) (q (a (a JiU Jgg) jVU)))) (l (o (q (a jVq Jg2)) (q (a Jp2 Jg5))))) (b 100 (l (o (q (a (a (a (a (a Jl0 jVE) jVk) jVJ) jVi) (v 4))) (q (a (a (a (a (a jVI (v 5)) jVL) jVG) jVh) jVY)))) (l yD9))))) (b 108 (b 104 (b 102 (l (o (q (a yxd jVJ)) (q (a xmJ jVG)))) (b 103 (l (o (q (a (a (a (a (a (a jVR jVc) JfR) jVG) jVq) Jlu) jVO)) (q (a (a (a (a (a (a Jlo jVr) Jgg) jVJ) jVK) JjI) jVb)))) (l (o (q (a (a (a (a (a (a (a jVc jVI) (v 5)) JiQ) jVT) (v 1)) jVi) Jgg)) (q (a (a (a (a (a (a (a JnV jVN) jVE) JiY) jVg) jVe) jVh) JfR)))))) (b 106 (b 105 JhY (l (o (q (a (a (a (a (a (a (a (a (a (a yx5 Jni) jVO) Jgb) jVD) JgZ) (v 6)) jVi) jVe) Jg2) yyv)) (q (a (a (a (a (a (a (a (a (a (a yx6 Jla) jVb) Jgm) jVB) JgP) jVQ) jVh) (v 1)) Jg5) JSa))))) (b 107 (l (o (q (a (a (a yEm jVK) jVI) Jlu)) (q (a (a (a yEl jVq) jVN) JjI)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (k 3) jV3) xhL) Jni) jVO) jVF) jVD) JgZ) Jhl) JiQ) Jik)) (q (a (a (a (a (a (a (a (a (a (a Jgx jV5) xnV) Jla) jVb) (v 7)) jVB) JgP) Jh5) JiY) Jij))))))) (b 112 (b 110 (b 109 (l (o (q (a (a (a (a jVD Jgs) jV5) jVM) jVr)) (q (a (a (a (a JkX Jgl) jV3) jVo) jVc)))) (l (o (q (a (a (a (a (a (a (a (a JPO jVJ) Jni) (v 7)) jVB) JgP) Jhl) JiQ) Jik)) (q (a (a (a (a (a (a (a (a jV5 jVG) Jla) jVF) jVD) JgZ) Jh5) JiY) Jij))))) (b 111 (l (o (q (a (a (a (a (a (a (a (a (a (a (a yMs Jar) Jck) Jk0) xnV) (v 0)) Jgd) jVE) jVF) JgZ) jVi) jVM)) (q (a (a (a (a (a (a (a (a (a (a (a yMr JfS) JfX) Jj6) xhL) jVj) Jgt) (v 5)) (v 7)) JgP) jVh) jVo)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 4) jVl) jVc) jVD) jVg) Jck) jVj) jV5) jVE) x8Q) jVF) JgZ) JgB) jVe) Jlu)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a JgO jVS) jVr) jVB) jVT) JfX) (v 0)) jV3) (v 5)) JfW) (v 7)) JgP) Jgu) (v 1)) JjI)))))) (b 114 (b 113 (l (o (q (a (a (a (a (a (a (a (a (a (a jV9 jVx) jV3) jVG) jVS) x8Q) (v 4)) jVe) JoB) Jg2) x8P)) (q (a (a (a (a (a (a (a (a (a (a Jpc jVW) jV5) jVJ) jVl) JfW) jVY) (v 1)) JnS) Jg5) JfY)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 4) Joe) JfX) jV9) jVx) JoP) Jkb) Jg9) JgW) Jgc) jVD) jVg) xnV) jVP) jVO) Jgb) jVe) jVM) JhD)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a JgO JRq) Jck) jVv) jVW) Jsk) Jin) Jge) JgF) Jgj) jVB) jVT) xhL) (v 3)) jVb) Jgm) (v 1)) jVo) Jka))))) (b 115 (l (o (q (a (a (a (a Jp2 jVi) jVI) jVj) jVP)) (q (a (a (a (a jVq jVh) jVN) (v 0)) (v 3))))) (l (o (q (a (a (a (a (a (a (a (a (a Jck jVb) jVP) jVG) (v 0)) jVD) jV5) jVE) jVq) jVo)) (q (a (a (a (a (a (a (a (a (a yYb jVO) (v 3)) jVJ) jVj) jVB) jV3) (v 5)) jVK) jVM)))))))))))
private def ak:=tree85 d (fun i=>[aq,aF,aj,ao,aG,aH,av,aw,aI,aJ,aK,aL,aM,aN,ap,bQ,bS,bT,aO,aP,bU,aQ,bV,bW,aR,aS,aT,aU,aV,aW,aX,JBA,JBB,JBC].getD i aq) (fun i=>[(uL9),(uB),(uE),(uS),(uJr),(uA9),(uAu),(uU),(uZ6),(uJp),(uCG),((fun t=>jU (t%268435456) (t >>> 28))),(uGL),(uBj),(uHV),(uI6),(uU5),(uJG),(uFk),(uOX),(uFX),(uKF),(uHC),(uJh),(uFj),(uCY),(uDt),(uNB),(uRO),(uAU),(uVO),(uMQ),(uCy),(uHi),(uDq),(uEw),(uDo),(uPn),(uE2),(s 4 9 18),(uFS),(uBh),(uAZ),(uHy),(uV1),(uZ9),(uIb),(uSR),(uCH),(uS1),(uP8),(uNt),(uBr),(uZQ),(uC6),(uHh),(uCj),(uEO),(uDO),(uDu),(uGD),(uBK),(uAt),(uJa),(uIF),(uQZ),(uJ3),(uRc),(uNz),(uEP),(uTj),(uVW),(uBB),(uBs)].getD i (uL9)) (uL9) 7 6 7
private theorem bu {c:Context} (h:known c (follow u5C.get 74 false)):False:=
 Gap74.udp (d 57 (ak 0x15d6570117c53e7c09848a61dc1273020a80e2b7c221a120a020d) (d 87 aq (d 94 (uB 0x50d0497) (d 58 (d 89 av (d 92 aj aw)) (d 93 (uE 0xb047404062) (d 88 (ak (n75 ["|n*ZL;;pbho#fo`L?O@R",".GQv}O=UMOA,o1i|46sh","Ba]usuwYYjJVQZPejMm)","0'U_qDjC:;@wVO2gYa_l","X*Rm4^.{#I/P6~5pOGs.","J~M2_3(>Mvp/@M(0v,nI","+,9I~F{`G?v9M>G#*,,t","4LpmUmRgCN}vzNkp^}\\]","6Czw6z2|r`Rk_N6#dLIL","4u0}wjjQ9WuN[BVW<T6y","(,(M.*quv0Cw(sh?]?Ad","'tCY/1&Ty'q'0)ZIdj@>","h$a?_j|m>w<6*cUwyJEo","mUAvG~i|.*R)%.IXL~8I","/(<ESMK*y#PKk+Jjo>Q\\","~a7Nj*iVDyX#>(mMw))>","mvZI+bui@gGmGEy2`/4P","PhjQ1aBNl[//@'JLB.~^","sMF&ohl\\Ik1K20_IG(E]","O@~7_.e?;Cp^P()Vz6:s","CYq5YXO[;f*~~v15@k~A","=0RV~v}AN'5RZcW/rcxD","[?4;:Vba0>q;mnwbfA){","O0tlHl&|t3?<L>Y.I[kb","HxEuySD>n=6J9SAC;yP}","Mo5<[}*i?'Pe8)cFv7Xf","#@KkN[=8k(ml~#}8+q?9","%lf=h_W,}\\prrR*f9;.L",")1#O=1mhU:tCf<kr9tSa","%LFCK2geW1u.6>l^f6N&","1~_B,5q?&$Cd*|n8mG>k","[:K&Pa=PL5NE(}3WlIoL","W15}9cY<?*.S;VRi]BoB","u]7m@vVfBT/#'lGMZ&Z;","%X<c67$pgl4Z0?mr(jbX","S?c1(Wn{I:3N(:qaZ6TE","7Az)95o/lmL3pA./U'+0","vl4=HvJWuzE^5n7F.Wr_","1AU?,3Qi}G5?_AwOeid7","`z;w~#LaJ?0?qi385%,c","Esp/%xzX8@7Etpb+Q.&C","e)m/{.o]gD9Jk:`TH}6a","ppO4os`Ss|MHXi4\\c4[<","BK#[k^_(dLU|>6hi[{_&","%v46&L\\Nu[pfo2PSX)WK","P3hPFm*(r033}VS,*K;I","~HYo):3sKg&Z~B/@wCRp","Fb]0rQ)sLlrigO5z%M(?","bFXaqD1ogE%kT0CY)HWO","zyoE]@_YO0\\CY|f{u%>5","49KKg8TAx25*8Tre2P@/","qI0(<Z?wr4Oqp+hm:c*?",".:S)>65t4mVt3A5='FiH","ipyL;Kl_&_$CU<3;2YD7","WFU_[P'_H>M+<c8RiYG'","6F]G.fi@\\SiD_pkoUw=N",")#_8h2dQh7E*KJ6ag$F$","f&M6.J&J'gl\\`;<*5u*X","gd':D|aKc#(;[E30{4[J","<R5#1,GtHaG$(@KbQ18S","UqhDKsYA|4"])) (d 21 (d 92 aj (d 22 (d 90 ap (d 83 (d 97 (ak (n75 ["M+`)k::$i1Kh_zpDS8,a","gw}|('O}P`iZqp~*>)A7","/Gw=[$]zNtr%vHsO7SAA","@NFiNTVq.kN@4:UxAUIb","@in3,v4I?:98x]mEVW{?",">KGd@^:'+PQ%BQzM~q`c","~%>C\\qJ7\\+S$]`@IN8iJ","_4N74oKK7EQi}T|vpJzQ","s/%`zY=aHPi:ElQY~prl","P[%U7)',%[QreS$PSjc<","Bbc=4x%%:C>q#NAPr+i'","(f2?mn$Oe/(f[O6+;|_r","wQ%t7aZO?ui3Gg</ZR:[","cYGzdZ0@95@?8jTg'VVh","|/VetQxK$5<dZPE{cvl>","~vW;/&_},7~5|7.Ooq#E","xR,{K=^MS,e1vVh$>Nae","s0=cLg76({m86}n|PVEW","xc@C1iiOMqua%46n=Vs/","3.8MH5pO1%}f(|c|Pi::",".ArF%Ke#o0cqc5.iC.Q_","Tfd\\.,GbYS*QRo.ig*1&","MlI[1K9uL~0.+#d@8p@P","zuOJrOQ3S=d00rHR^BO$","ntMAxf=kM8q.a@4W60om","TMq5>}qtbB:^gBH7UOW4","\\1<uLvoJg2AF3fDdCag`","7tK4a]Z[i$g%uTCAvrYW","X/ta6,+9Zo533=x01`g9","x\\rh,%V6Wd64V#mboc{/","2@;&%Rr^WpBK1K=wXe}Y","g3DQ,>7TR#M;GjE}AcB|","V(OO(f06vCMA/?~&=$8`","#8`h0j32MZD.vY_fvKeC","N>Zp:[aI*doTUn\\l1*jo","f07F)p$NJS)AtEB4;]+a","A%7Z/(2yB/f&,XM~1^;6","[LD`pR`gt$(T+|/{tP{c","{B`^V#|[FDE"])) (ak (n75 ["I(.t/|y~p8wX15i@6jm0","R5V,n[fxC]8U[]}D_DNT","v]+V'D>)FyW8QR)f4hGu","Wq&4i{`.A2GaOn|ln/_E","Ef7AR_gTh+IE^p(QV+3p","ivc%e\\L.[R6O6+]+4f$J",":78@N2;05?DG,,1igZW]","Y+\\Z>Q=qr+%@N=E{*c8E","UE&J`~lm$~rF+i9>0LMd","?(R=/klwCNevzFj{i:8z","Q&fTt2W>t'[M0<(,AVrO","c5ggW{f\\(IdeCkSRJg)Q","Chkp1)l%_Vyge)wveXWH","3^@#2GSTx_`R=Fo$0F7h","~34C(Ul7DdjhC2q=Rq>b","[p#hc0tz:B&dh1aO4v|S","R=_M:$i<%DYnhVErg>/9","5C`#U%hysGA2lGz?J7Pa","L'.j+uS0My=Qf[Wsg~+/","+r&pD6:1mEh/a0y@Ng<[",",'zVwA$XV4{2ekx@vQG/","{z)=\\:#@F5&&wTDR)&;?","KX6Q;yYs/,c:)WphfSR^","h/OydYt'o1OVVdG<A6N@","M(E'nP')*v<'dBo&g>l;","2y}@AAJkM0G|\\k])%&)"]))) (ak (n75 ["3$n3Pcm$PMvI,mpb]^[n","JrM\\b7=_`pb9`rZzk$|1","]i4_)0w{mB;UjnpgqdYJ","w4CS_P,#G)@?JG;a+:)e","i.2T|NMp13e#1u``5*6l","_Y1z2l%G[iQ:jpA~jHVW","c?dgc]RIPZc\\o=:YlXHX","PQ9`vMAyH\\,4zbWka(Kq","ZaQ5gZmK5*6<v]w%#`'V","PS{?yL8b^l9G^=9F\\*x7","3=7?OOK5#[>uTMN/(~TY","`e=[<r}yGbV0+(+]5OaI","6xi(M,c:k_}?pXzaSW`%","AQ7Wd'M/4|(S6[b$RR\\7","s9ch2tS8h*f%{?l3cOWn",">Bv8_s*C~lYU3ZM$Pce#",",1S'_\\\\|%#d}YieMrYR_","OiS4AKn\\)G2S,H6zBSc&","1OVe~9(/8M)BvIXP6.V[","O,Dje=r~/Vo*5lgoej\\q","=EtUs[Vo^4a~cH6cktQr","(W.`j>P40qEWIk8:y$#1","?#EK:1ZxJR>@t*lt,T7h","=@=\\^uUv$Gy496hU\\)?{","|ClJ[j`|p|]?{|Bc5ojz","?\\mnV^`]skG`cC7xw&[p","ZUPmz?;q|Z9u@D$EdmkA","M*PNgNIBbF}5Sj=8>$mv","?0rsx|)9<lt6S<j,K/0V","LpeZmSBI}=%bQ]%=Pz@n","%<'].<iZ}K]/[vlE08$'","5iornl_x]7tm@Ys'Y0+5","{kiby^}kNX?Lbo,OhBBj","xZvSP;$3WS&.kGK3I,t6","CXW<o55OMxoRN\\pk>boB","%%tk`Zf2W2Zk%(jk.j,o","/nJ2#/5:W)Q||ay||x_M","\\w{=zriP>L1tGk3u1*K:","0U>BHCU{]$$M3kdjJ4J6","`](mYb{8yRhHQ/dkZB=1","8K1Pn[:/S2.)(TUhX&50","W%|Z\\`Ex9"])))) (ak (n75 ["4x)tkOW10p#z8PaI}Fq}","xYcYJ41`cF}n_98I+)lw","43t'l60o?XJL7k56Yz)*","hT#|(ib+fl5QIR,Cv6}&","&j3e{*}[?^(yZiIL7(fa","aFec_c)[REk]Y/kLjy6|","*fa;0Lq~\\@.Ggrpaegm&","'=Mod8{6;Do<wg`8ix4r","GPyWLh<85ym5uTQ)*iI~","WW8G]}OJ]7hG)_G;W80:","Fi9bzWe9bRQ>:vEDCVZd","CLs6'TEa}p|J0L.QN\\mt","kg#qC%?AL=zyJW6m]is+","c,.:EqH.}0.)n8;gu:<t","($xISE#t]V3O$\\OFC~}R","O;F9|v+4I"])))) (ak (n75 ["&0_IdjN[<ZEs]F7r`h:f","7zbBj44XUJ\\A]0ufv\\}M",">wvg3:u7qrYb}V>Sem]y","Q}}*9J1ZJmwsn[aY{@4O","c9{AMlVQ|N9LQ\\x)T|P[","VMLKuM8EjE=u(.}v5|fp","gp)6GUK/C+2B0S:5XM/X","3Pi]5a5SX(}W$&1Vy8=F","L?odT`*M=1x*eFWDC?U_","~>Sf+IZB)LZ'r\\9En*S&","*erX20.9gXvlP%8[+,)A","}Dp<UlK2t/4&Bt_4IZ]4","HN30Zgl#>WO*#):{#h9|","rp+OU^C2zSsZ^t7ih\\^7","]SwlqO0F#9yLul4<*\\1^","1Koam)\\Ei&Ts]7KKAKWc","UB&`g56j3XAn5RxJ<*l|","l#Whn$H;xw2mI9e&@b`W","uP;67LH[,u|Rf`OgavlZ","(_3j]'n;[y8hYC5s]ig9","OH^YP$oSX)Zb5\\h3,2qi","^tAD0hQ&$zH$yAB&gI:}","W@Qt)$v0j)g]P_eaVMi#","<yeOs:G375Exi1C'egUv","WunGyHQ?xWArBu%3(fW%",";\\Njf5;iQ|2%V]^J2#go",",IA#hiPxt/nj3Q7rCegO","%_U|gDbIVVD,acNxRw\\2","'qnTjW}6Set9s``'[z<k","AoL;'zhL]]Bmv8lbj89%","bYpRxmZ5>O=4B*Aa8RsI","h{:pj.o}4l#]/dGHq}wN","oAU(mj'08Zal^_fh?}vM","~#pLm9cGOKJQ.wioS%X`","h$X<7\\Cx%G7p>HMds0Y<","vn\\YfIPF0?1SJ,b`UYc^","H[B2@Yr3UO}}y\\U6gOgu","*CR%l[mR{|`5*3z$I7h,","kNNK'r'&n{hd+V(PAzqG","q]OL4?mYI9ckL.SsEfvt","s(cyPKhn>C)H3{^9pbBZ","czj]y/AWjElYB<q$OXJ|","t~`\\+\\[Z=tNF?p@HCfo`",">+Dp#aS?Xkw*Nsm^HDa[","r|slD7q@I}S$U<^|m&HF","s==h$WRE`Vd~c`g{3i=N","TOP<iEKPNx*>_Z5GBuLp","`l{i#+d])/8H0H)_@:</",";hAjMjbiz,_YpTi'pLhU","u@j|`}R7KZ%3/@t+v,}9","e^S"]))))))))) h (by decide +kernel)
private theorem bx {c:Context} (h:known c (follow (follow u5C.get 74 true) 87 false)):False:=
 Gap74.udp aq h (by decide +kernel)
private theorem bA {c:Context} (h:known c (follow (follow (follow u5C.get 74 true) 87 true) 93 false)):False:=
 Gap74.udp (uE 0xb047404062) h (by decide +kernel)
private theorem bB {c:Context} (h:known c (follow (follow (follow (follow u5C.get 74 true) 87 true) 93 true) 57 false)):False:=
 Gap74.udp (d 89 aF (d 92 aj (d 95 (d 4 ao aH) aG))) h (by decide +kernel)
private theorem bC {c:Context} (h:known c (follow (follow (follow (follow (follow u5C.get 74 true) 87 true) 93 true) 57 true) 94 false)):False:=
 Gap74.udp (uB 0x50d0497) h (by decide +kernel)
private theorem bD {c:Context} (h:known c (follow (follow (follow (follow (follow (follow u5C.get 74 true) 87 true) 93 true) 57 true) 94 true) 98 false)):False:=
 Gap74.udp (d 22 (d 90 ap (d 18 (d 95 (d 4 ao (uA6 0x84a0a10227ca1448508175c75111)) (uAZ 0x82482420212f24292421353021)) (d 4 (jU 5308944 0xfb9e583260c3bcf4c8ac321d9b5101) (d 25 (uEv 0x1f7e7a2c6986082fe7cd02084045074006dbc4) (uAu 0xfdf9f45c74e1c1837f3f3a1224500932247a102ddbc901))))) (d 4 (d 18 (d 25 (uFS 0x1f7b61a618687c13d12474c002c2a8ff24f37a449) (d 58 (jU 5315214 0xfabe1a618e7fcf549f893973a449) (d 21 (d 12 (uNj 0x3d5ce290850f01d041a440338043a80c229) (d 15 (uML 0xfd7434c31dff3082534c49d2f8a2ba449) (uA2 0x7d5cb1a618687c12085474c604e11904901420ae49))) (jU 5311122 0x7d53d89ccd09e028452208748a21404e03)))) (jU 5308943 0x3f583260c3bcf1c5915865db5101)) (d 58 (jU 5315215 0xfabe1a618e7fcf549f80132e74b1) (d 21 (d 15 (uFy 0xfd7434c31dff3082534c009a5f14574b1) (d 12 (d 25 (jU 5280410 0x7d5960e4c7072287454427933c10b86c0a202751f23d) (uVT 0x3f565c1e4c783cc687a569493e4cf8143d28da158c227ac7d485)) (uF7 0x1fd761d3871effcc91269d38252357ca9227f44861))) (d 25 (uHh 0x1f572c0f0703884fe7b2883f094c0190e4) (jU 6331028 0x7eae5c0f83c0f01c077f3eeb28fc338da13a1e41)))))) h (by decide +kernel)
private def a8:=tree85 d (fun i=>[aj,av,aw,ap,aR,JBD,JBE,JBF,JBG,JBH,aJ,aK,JBI,aN,JBJ,JBK,JBL,JBM,JBN,JBO,JBP,JBA,JBQ,JBR,JBS,aT,JBT,JBU,JBV,JBW,JBB,aS,aL,aM,JBX,aO,ao,aP,aQ,aU,aX,JBC,aV,aW].getD i aj) (fun i=>[((fun t=>jU (t%268435456) (t >>> 28))),(uAd),(uDK),(uJY),(uCk),(uAf),(uGp),(uCj),(uWF),(uIw),(uMC),(uFT),(uIG),(uME),(uFS),(uYs),(uHC),(uE1),(uKh),(uFg),(uEw),(uO7),(uZv),(uBK),(uAD),(uB4),(uBi),(uAv),(uSw),(uGP),(uCQ),(uCy),(uBX),(uMb),(uIr),(uLL),(uAt),(uMH),(uEL),(uDp),(uJX),(uCG),(uCB),(uP5),(uFe),(uBQ),(uGD),(uOL),(uDu),(uGq),(uCH),(uFB),(uFZ),(uGn),(uSX),(uDM),(uEk),(uD3),(s 5 10 13),(uOv),(uAn),(uE0),(uKF),(uFk),(uGJ),(uLX),(uTm),(uIP),(uCr),(uF7),(uBq),(uA8),(uEM),(uMg),(uDD),(uOk),(uBW),(uVt),(uZx),(uH0),(uF4),(uRT),(uFG),(uLI),(uYo),(uDA),(uFo),(uHj),(uFJ),(uEF),(uFE),(uD1),(uHm),(uRE),(uXF),(uTH),(uK4),(uF5),(uJb),(uWV),(uaV),(uEP),(uQA),(uNx),(uBA),(uGN),(uHM),(uDt),(uAe),(uCR),(uS),(uGB),(uEZ),(uBs),(uJ0),(uHy),(uHk),(uVp),(uGO),(uC4),(uHn),(uGE),(uDP),(uDw),(uZz),(uLK),(uG9),(uCm),(uHr),(uE6),(uBC),(uTl),(uG3),(uET),(uZd),(uGw),(uC7),(uJl),(uCS),(uEb),(uNG),(uBB),(uDT),(uBn),(uJ1),(uDq),(uQZ),(uC6),(uHf),(uKl),(uGv),(uFC),(uEe),(uCa),(uH7),(uBI),(uN1),(uVS),(uK9),(uQF),(uEY),(ua2),(uIk),(uBz),(uVW),(uJo),(uE7),(uHs),(uQT),(uAu),(uIa),(uKz),(uSk),(uVU)].getD i ((fun t=>jU (t%268435456) (t >>> 28)))) ((fun t=>jU (t%268435456) (t >>> 28))) 7 6 8
private theorem bE {c:Context} (h:known c (follow (follow (follow (follow (follow (follow u5C.get 74 true) 87 true) 93 true) 57 true) 94 true) 98 true)):False:=
 Gap74.udp (d 58 (d 92 aj (d 89 av aw)) (d 12 (d 22 (d 90 ap (d 92 aj (d 83 (d 73 (a8 (n75 ["5H3bM@]JRs^3\\lt:N4@","l/<kH`oT.?>gQX\\/(Xc","ojQQ^WL,)eu`=zTs&o\\","*35^cBa.IR6tp^i_@9y","[Ow\\X1_i\\Ge_mC:zyzh","0V}|}|ax*E)_a<ieH~~","2C@q}pua+r1{9NNPA03","&Tmh)7@l%\\J]A9r(jcF","/:f2f:$nES{^dNv=57l","T1nM*vA{<m;P:wn{HN{","RNC_`ZOP_*X$&*;YeSM","t_`G6R9Y\\PQCQQ]"])) (a8 (n75 ["*noupyJyd:v1Jnc=E_TO","{yIw$5M_Apx<aXZLXQ2(","NRI.KNnMzB:vc5_8E(kX","3X<2NgL@fj*'tRksTvjB","bOGX\\%>Gmbq:f}&$`o.s","5z9w'u55K>q1GXmigq,<","iNNqvqo*vqU(06)(#y+}","::`2.j[,^N6)TxMul9x`","PKp~Lkw?7`L/Ax;_WkBn","GXh3j3qvt237GV4.Pouh","g\\C2h@8~ViUQ<t`i$Gsz","{c\\;Zy+I4t4T;gCMuw}G","_f7UMd>L;B$ZA+Ht\\<QD","T7P%iZ2ZO/*kUYf}%=o$","|PmJ(2s~W.]p5EA}Mh8P","wc1ITZmioyQxY3)>W?'+","ps/0.K&a\\[gF@U_^3tC5",");~l2o~,_*v[r~{z;%a>","QN,PsM&ZpmjRxW(~N5v5","jWgpYF2bm&L%+I&h0aAy","E#3}rT1IC\\>%'uZ~^d=q","p1GQ>WM&K)'nCo\\JUX0A","Tf|B7B\\Bit=cNGy:aCMT","Dy#\\+FF,)|5vEeSH7vYO","|O8MKUS:k)6/j|sXlOa,","YUrX}r[:z_a1m9O*}{f1","H4Vl6;Xr\\.A:%6p8_^bt","HTZLWh+bsuIB5s%F&^gw","3J}_#A8UTgm@P`/.M}c>","{G8DGC'T;M?C6TiKO$;|","(.EZG`V8\\sOhy*PXO'&|","q3[:QwWNKvo=(8d5#/R(","S&F`<^pPo1NX,U,n_lMs",",kXCXe.A7*}h6Q9uDbDK","[bX7Tiy#W.nK&R`Z.QvF","tFNqN/LmSu89]<f%%r9M","+{4wgOBgF+)|6k4kH;=>","[>AOl(D7JRc(kPck$yIt","SOjHPPf]ZXqTn$7#N$aR","G80s'uh[kPp:C];%zYw7","iR&7gEzn$]67KlQLCW>M","#4xn{@(@:\\V|wtqLtUD8","AAmw.%/#;pt*1Fa8zDo[","%y80o39OIkUR}g(@'6Jl","B{yJ|vhpl(6C>ziXTr[&","V4>:]_#xuUb~IBZ7V%hR","NM>#)^6(\\xB63SK*r,C%","d>67a`\\UgH3p1A}_hg]R","~Z2(X${e~w~%TVbM\\AXb","`T@?;|+H.]l2\\H\\&uAX\\","_AU=_V7YdslL3;SZb^@_","~Kd(^?2l8^K/f%gBT?Ch","9)DlS{PH^s5`sCa\\izVF","A14cy>AtSx^{z2JGmGw#","#,Kq5HNl]v|_b,a&aeTI","5XKz:IpnD4agMTJl8hGr","+X~G&;6<Q%44{{w>v_si","qw^l~~^1U1sQ89NTM;dQ","8yd)1*3oalD,|vQ$BMSt","%)OL)WMKwHWjE$m&wlkb","(MLLP.Y;Nw#9gV`v~>JS","V"]))) (a8 (n75 ["VwEb51\\~XhwV[T}ZzmEb","0EJ%|q`eszWb%tv#iIa=","CZepnW52mMqmgQ;ngZgm","B/uw63IQgt=;RL*0C$1y","u_:e#2<heKoSb^jxIiH+","[E#c4GjRc\\?mwsnB/4aU","x.PEQ).fl||7gvX(art$","L7wHu`6]m@#=kMH`O()K","fu7ayIu.OGz>`^J2DU=&","QWc}lP^6>W&Hq8b(jakE","&9.Jcgv|ru+o{Sza0Edp","%Mo>:e>l&'&$66>DI&Df","HrGBFNz~z+ClG;1DBetB","|n?#~TB1:#7w9)@V>yZH",",`8BD]7l^`I]uWPusz.:","9UQ0%+ei*o]Jga(m:}X\\","y&49.>n\\?cb]Ye`rE.r:",",fi4u]8A5@28k)~#(6&V","emIhz*M]:)U2[H?fik}y","054jj)c9%0=%~e'3zDQ0","\\Y;9u#Dj_{=mF#K2s\\`S","I)fcjWj_^*3fQ3JKWVdg","N;H2=&ksrd$';%'Ey`0/","u40sW#g*ben@Z^QwwS=t",">otiwn=oG,AmBBaum$cL","sj)6%{rvn@?`E<}<_$K_","%t$$s`Ldx)[N0z?@{E1i","`>ta0jnv;kt=6Mz?ho@x","6^Dlfe6RIk9VRW:,(ecc","n<ph4\\a%Ezq&=Lhr\\Mgk","Q_~hun2RT3|w1CTlT]6]","F2W[KXk'yt2#4@%8M}ii","f.DUe(ekk%ucmc;iZNeQ","X*rk}PerT^~o_N6Am*,p","~:C$o&$GG,zUe\\fSoI0L","KIeB2|AwX#;L'c^cpgUI","H_94t4j*B~JRjrx^=}~(","U+Op1mO23s*h/)l@veEK","9;Wv~8{P\\EJd|C?F{n)k","G5Ik&O90j?^^pyTIbkPP","t3/0OeH:[^':0sj'epky","%yS1nAK=5Ci*luC=,V21","zF<9UFMhyDgsL':7P/Yt","kYG4)P%h;PBf+)n%2Z~[",",9sx,N\\WSSwq=)`)|@<D",")E:Lm7X/c\\Tfyqnfuc@2","3}A^"]))))) (d 88 (d 21 (a8 (n75 ["G\\mi6&B3$MP>=YtPs\\u0","J_F4g#bpMzoFjZ0a}O8x","{iK&>$4(y/&rPuC?JDo\\","|lzt@eO2UrDz6kO4\\m2#","BdP6bsbN+6ve`&_CF6\\3","YhZ8<'_=>WhM7x8o<eVI","0d<UHpqP8oxt{Xb1)b=E","~f0vkVgY0RNvMP15j:W>",",GJ~?FNco4HCmIDbj}>[","zgp.k'J)nGFo~OB>[b,{","c&qds+]W>AGVc9m^]//5","iUp,{ln8ikG6E<f5*{6p","wv:hmEN|ZFbxnDHE6m%T","BdJ4J&H)W}`t3HNI8Ft3","yIBwBliCuU0|TZW9A0CW","e;LY3k0A:b2s}S<8:v0o","NS.H].3J<q$),sMtD0PJ",":\\]D]+/D(B{LMk_P9wD<","jx1?`]F)WK#bjANp$gCg","%?GZ&h<b;K_]fNb4VN4w","'xa+gOVJHy0[i%z%e,/(","z=\\3D\\w&:c2EvEd%GeGw","CZv7udkSA?E%.mg~,ZG6","GwVxp880?\\7}+vWi#K5C","bM4+xjV"])) (d 15 (jU 7408148 0x5f8bc2e917287b1fa5e058388bc94d5d08bc03057) (d 72 (a8 (n75 ["%>b3[pFhL[0bWHDg2}4%","m)%LW^}BMp*(c?A1zSPa","EB9?oe|FP$n<Dk}z%2s<",";wx,%.u`v]TXh=+ezi#B","b:`hyn\\Ggt4T5'|]KWfB","Zk/x<V/<)[X%_^GLI~~*","EqTw`}{'re0<iD6Q4xGf","RNr)1r?S|:Nx_J`Qw\\\\9","PzO1P~dH8SC{$M|B&R~g","~hts*u849et8@|^)JT4H","j>QVI$_EITLDe*H}owP;","ep\\<q$(.fvP?1}=8V]TN","k&R]gH+^3'~zr<~4s<XT","R9xLcsq;m)m;kROq{5TH","qr4N[PxD9t1G9&'S&ar3","`j0Fc6Kbo$9P3BD.q<yF","DYe8nsS?MkrI'uw?|@t4","l&JUwd(obzFBOSLt?va|","c*BfQ#oC(6rhv:Te}eK8","amMd&/SH,k1d&`)xB+Xt","ZgZ#1`FXy2^0JciI5:w3","g>+Tc]h2`GY]iZS,dJVt","GNl;FX3J_klA*e=AZ=bO","4FvQv2Xs3qco0Q%C5q{J","@vlv~E{^IAoHyDbwCXIN","bu&spI\\^V<RQ8tP}O{R4","@=Q~{2$pi\\,['.%[V\\ky","A*/5>m]@Qv89O'kf%uM*","?2G_V9?S>Wa@:nfO^qWW","N3.m,\\FSGTzyQzLkppAq","j8tPOw`PQL.&yAdG/[F3","Q]M)=kcFm81t/H9Un"])) (d 111 (a8 (n75 ["$2?9#^mAo;<g~\\TF?i@}",";qh)V]P&5}VKF[%MW?AF","rhgC/NJrCB,a|Y<P,yc(","J),UbL,70*~s4I><jVBW","C6Gv(zm4$6Z{dwDm:Ta]","1:fAre$2wX~XUzPQ~6bw","OX4eHUj~JlL$'m|RLEOJ","i[?aq|mz4r>Z`N0?ACpG","VyS8<h2YUf@),YB4#j#W","T}+?I0j8q2<TL_|x{3iH","5{h3$*f37P0MFg):y+\\U","nj..B%_Plsar9lkTPRI1","G:(i)\\nEZ'8I1h/8FQ;|","%kSQ:,gOP9~pOUR7~jd;","&7T>DmvC1@J#n9>,WSYN","4QnVgX_$;Z\\FrP@4E5SS","bcz{8Tb8uIl4A)`2EBlr","%vCT?`1'}\\~ST(B/TJN/","#s^UXGA6m1kt=%Caz%D;","Jg.O~gfT`KE/IOp,X04t","TqIa/ukg*D\\VRPc|\\(+,","dao$pUI@:iB'Dm=K:M1e","CkD#|k.?@SShossZ^Lu5","\\5puZ@%ccB|dp]:E$C/a","#m'3WA7V~d+%2&D2g]dJ","E6ZMFwJB~Bs%Tx6bW#z$","F>$5hUZL6Oljqh6AMl&y","e3Jz3^4$9tJPuBLB>v^o","duh_>|AbQt2b,aT_VoFL","{*P2q`:~pm8G(hS2cRuR","nstn0>jX:_cx3=i:h9<V","G?f)d2q{|,k}JE:N{ETL","_i/So3{:E(Z367mq:Kei","A;9BpdY/m]QrzSxBEF_M","BC\\?M=iQ[l<%Q8vox'F*","OESQci3hHXf@?N(~|fqd","P<5uQb~Qe3wb8M:o6R$(","Fn8{FzJ=h)?mp6713;pb","9|N/[&KSi?ZZ5BNVw{s+","gDs.'3HI<;.t,U/}o9Ls",".+0`S{a#|lSAwhGnJ}I9","Vw`xtq$8Enl@3F1R2,+*","D3iq5PZwj\\+9DH=cMQ*Y","gtmP^K`iH*R.D[<TVo52",",ty@}{HwD43.6Vo9OhjZ","4Osu3Wh=~INw;R2\\jp@F","QzH~w]sp>9(.;?/b7+pJ","zd95l~=}lY8G<3u|FnH,","U`D#Ax:+zGy;%Sb?H_[)","=RKPe&UDkmZQq\\Tl\\2u}","Miiqf=>s/uO=;KT'y*V\\","_0yfj>@+r\\6ltY<_Cl52","Y:?UvxmXvLav^i.4}wiy",":xZI%~8}W;S#_dA6_],7","A(Ms]nZgWSSK5&ZLEh|e","PPMGdF4soQ,})p$APp?c","[Zyp}el_pRbg)*SB_\\hN","=:~A|iYZ7VM0:\\x)BS);",".g?jUhtD?f1X,V6(C3?H","UceY8grEjKq\\RS3Q~/yh","`T_Dpvau4N1V6f`4?@q(","YFC66|WCJQ46n9|quDSq","+0)9$6&Ys0=yk'qR];@:","<#SosddKVcK|3_=Lq'U^","Y)Tc?q%`>OQ;3Cca>wcd","w#^m6epnC8\\.*@Jz6Xqg","M%)y~/a5>jA%ubfZyP%5","Vdh)@0yRwSM.%_pdAD0I","tGmxB'A*aZuBN^ZCw:zn","`L3<0v^3xuR0kMJ#b*H]","ON'SCe5dc|yXAINPk(Q}","En6PYnu|nH,{/H[x~6U#","#t)b9Ke'Z^/'d07NSAdN","D_r;r~Q.^IB{xbYZ,KJu","w/g+pz)5r4$iP/?C.wmj","S#P:W2fq)9q8WyWFXXeR","W:w:bE@lUI\\=*w>~1E[(","fjba[/GP;;grlj9\\Qp(n","^vi%<dLZ?p^3V/M."])) (a8 (n75 ["F3ney|C$s;]pzg:5vj10",";k:vS|0Wq9:T3pS~0f3p","ToA:>ikBda~._B}1[ch~","clShAK'},cWZ|~ul[p]K","o[#+7{xUr,AKrqSaUfVg","jTwRP+T=/{\\=ZKRr950b","l`azNBmF13u`3yx$xG=O","5\\Z=I1iVlvcqPC:WMXE3","|DBFXgW9T/S6PYCa\\Nq|","$<N<_@Nu#_@;/V2NM&iE","BuoPs;B8qbc\\dFyieY']","(aZ43_L:.'9J/qsHl4n/","HnKSM=<]na[U>%Mae+l/","O]{UF2AB%MG)Oeq(n9N,","z[/JH\\C]mQM+zgp.bf7E","N,ra]BMhKHXmXPlGWq}k","eRPyRW4:n&nqMi3#M`FE","87vJIKAkZ0H)PedIM]2^","v^p)5'PYg<s;{EC837:b","tw_9GLta`A[d%cpi3q/T","zy:}iClR)dd;;(ZE@d}F",".c5;$3@Z#%XLg,fo,*Kh","5wl\\T(_)|I2Wfb'jpi"])))))) (d 73 (a8 (n75 ["*o8DgkvGGZSNL8r.z'3I","w;gr$D2s.dyv0LS)]uK2","QBS,iLE2z%|rc'z9=unc","oCS0hM_mkZ]i\\zP]tgu)","yx2,y,Xf\\mdQuRGK,0uS","X_dcZ`iIIpu}68(b$DVc","4gFkkPHy7>s,<w)[ghKw","|*JCV]|\\|xMHwDE(a'3:","WLJ,HdeoJ8fg<(uRktr3","HHt0|l{ocaS8CCw#|jo8","#/KqQeR,kYKDwZ(tv1A?","?rL/cFLJK}\\]<U2F'#ME","G})Ef<)bnOW68`S`cZtQ","(6~bB.$BY5|nAJjgfUc;","A\\%}?(.~Nki*jdCGbV,F","eDy=m?}RK_`o[bVF@F9@","&5Kn:2GJqp>Kwz]W|,:$","E_#H(%.r<Hi`V7sD8%q0","XVl:nNB%qQ=,~8/]L,]W","$\\|.Qkn:kz)k.0zqlk4q","oX;dNCpX/>\\Ss@h,{5g^","BpT)B~D[pEWRS)nxu@n&",":RdJ?'ACN>IE/W8gGY@J","a3,mvX)@uV4zNhG'=GoX","UcGTdw5p|f*N{Ifd~Z1n","\\_v(Hq?qpx:_:sbYns[@",".t2T#z2WbX0<r=bcE2zG","_ya@ezNyA$<~^o1GNkq0","MF<&qYEp((]Z5)'\\2a;<","(hW{HZd7?deTV?M.}yn.","`t5SrLvz/CZiSU=uogZa","%A]g_mqDb+/:{JX+^[(f","$<:Ty]AV%#b'[s(]My>B","Ua:brk|A{99#N*wacyeF","=ia?c#<i=1&S|dnTdJL&","=/\\(I^A>OpyP6H$#TKCW","F,Rc0hA1z&@g.akiN#|`","zAzgJ\\c#.AbYxmAAf&@,","3<U\\s26=,tn2.Aguf6:|","~O\\)9PC47TBjpnoMmhzg","+M=HxmNehq3PIUI5Y}F\\","o|`CE^O4Tvv;E}O\\k02K","3~v$:,O`Z@vF?$ZS8L0A","h>ftdJue'lmEpJ\\Uj_0%","a.t;ci<6QV"])) (d 72 (a8 (n75 ["\\sN21F_}'gx1zy5;^wqy","q*>93;nN.y1VO4s28a&t","^OCU)D]UF|}I14X'8&~g","Hd{\\.5[Oo#0P@BXbN#C2","Kf;s2zZ<t5l>9<[Rkd<@","Se$B/{u]@hU+NZ_>VR$l","Xt){;naa(Oc?5c@2Yq0u","zz,y\\/qSLwDqVZCK$a_O","=O<]~W;FnLEanPB]Y9+c","Vo}UIu?cro.d|2i1o5$$","D2>[YT>|6(P;m{N)/,[)","'o~GwJ.)'qigCR,132C&","[:_[BhfI(LysT91GB%>c","BD[J\\wnsk:eHP/'{^bh7","I8SkRQ1>9I:.xl'mI<?^","Hy7MF`PIo~8Wnked3hJ?","B#u}X}nF8+#?a<uZz_,7","xL6n=_?PLwrD*.E?R3`/","(w$ot,`QYzKbs%A|SG1#","7kM^,0NPoaEb9<3=lFVJ","f?I;j)Qb2hHl/\\tKb7L&","AzTPM&8auDUh)'K/9e]R","cym?Ym+t\\ZWrhS.C`BXS","*9hnO=Ri(Hgu8W%%0jE{","a0P2&~CUXh0r4nTWZO^e",":6WN]:2Vr]li\\,+e^JSv","SH=ee`LX95@wCaw0(Jq<","9?n4`$}kIm9~5:5s|V,3","c^~@pT,gn#bSedi*OHbz","Uk>LG=Y3($73^h|g*]$9","LSow$uIN8v7k)oWOZu/Q",".?4;49)E3m$1K=#6$Bk8","IQ^8&mmA)8UekA%45$u>","[g]?cx3F"])) (d 92 aj (d 89 (d 84 (d 82 (a8 (n75 ["/ax*9;VoC7>B%<D4)%g7",")\\_yHIV6GSORzs@xuK6d",".2{I,lG?:IwNSj/3wsgI","FXi4|k9QJY9]NGNity=b","i(m?%(K7#3Q]>L+NO}GN","iCPP>iWHE1t.V}Kq0pmd","`uMU*=d7#UM'AhR|&SPi","S,@YSJI&aFPGF2Ow>Ivp","Dq/SD]{?1ktG()`q^KQG","Ll_qFA(.<B]hA=$0ZtH*","=1IL3dh)6#j]*iGWbojb","R67A~iwDiT`1vEppJZ1^","JSt5*eIynbM`0b[m$~M6","<cR3+7%I+f?(%^Xu#6+A","Ee+olZ~=F}JvHth'04FW","+H|K5eJ/>2dkf|OL9IUt","L]xix3l@@v1`C<_u2|O&",">ISUGbZndO]L/kN>&}z=","smA)D`Y8T|:%)~w~=Ic=","W9sOn^&;cJ:+awL*yGf@","/$qbPF7w&u?6R,rnIauH","h=i)#mV[c4|</lqa'3'f","K)1s0/$;LcPTH(MCYuBx","VrT\\|R2(Crm;*NaP.8sY","ZeHD}}~R,S4k1c+*w[_B","g{zRA_$tM2`,w|ZypDd*","UNPI5<V9S^id[3'x=x<d","IylmMO0A~}}Q&ktB|3Fl","oX.D@Yhzo^KgFXj@'9Kq","3R>Sp?i/4:UEbY/7fRa/","+/UmB8uB/lCTKH|'a'1k","g`z"])) (a8 (n75 ["$9)ap1WZ*84${QaQ3/Xq","]D?_3k'$=~:=,vfd+,@j","4ilAlL@AaH*aY}oC$h)M","94#Bk4$rcTnCf8z[dP`H","\\yA(3qq]<]N]d*W45>jp","xQ$kS3p]?873L#WVUj62","kM/d43TJ.~Q^%9n|n0fP",":Ng]?*NF$|kV7q+E0lL9","KeG[yMGcIz7/gv/Lu3YQ","A]y\\@=FYCmWZ_Tze'}}B",")&&_8cCo.X`N?:N_iJ/&","Cu~f(kv:;QI+nQ9n;DvX","3DR<qHb_Up8+pw#)3Ik)",",WZ_257$w9lr>=RoqaM%","5Dug2+[oB@Fhx/kX,*Cs","aA)YI5~MT$P+ILqW}O+)","je05iWwuAWJN\\L41vlv~","8g[R0&o)~3|<O=^9,FIX","eiO#yfSr\\mee=Rq5+I%~","QWBygn^n`59f>90aU2I?",":#[g]^O)jiz;c.s[nr}W","L8qW#'4po~O0C:|@\\L][","`dx+aWxk5~P@wDZSj7z=","qWSu~UGgizVuW$_#e%ai",")X.7Wi.qUd7r6i`CinQL","8cAn7CO)kS~S=d(?b#..","*Rw+:_9yZ/i<z$uamgVv","}~T=(_rO3Q%sN@QS}<Em","Fmfz.ESE9lK*s]hI0f~/","U4I.jVg.[~)y,l9:3ZJ{","6.H)p#EM?}3$wQ(B/NFj","}K}RbZgk7h2XwQE:<|eh","Xhma8>;p3a(B$rIC4Wni","a_JM?B}B31\\#1rG:7582","y|^qdsfO]^4s_l[/|RC~","q4dID(5p;LD#*jqCj;7)","Gt:Pju0Ghj3{R&UpG?fV","Fy36e\\N|MTDq9qsFckx?","Hi65t,k.o~rvQI2Ufx|c","(B='e)CMRxDHaetj\\@[D","Z1_CQMh#cc0sZVaWx;?1","_T}D^uV6=$H\\%6GIhDS(","XR?Uj*1dN(\\ZfRbS'M2d","R:$g.T8B27Y13oG|:Snf","/9L\\xp14m$tF&0$aVI.)","x5s&F\\dp?M[*{k|7R$PZ","/rA&CZH?+Stkh1kpDVF)","EqPSfc`|nt=+2pqmf7<H","s]tXX0P910B8s/c@S5@R","]Kzr.kkrr~R%td'%[2r1","\\G2]pYh`j|^HdK8EN,ww","Pq8lf^w>[EkKLY.c**1+","mqiDu):u|g2t(5JX%5/\\","1%/>7%IPvF$Ls;~Df0\\v","eyfeMw7D|//?u2GT@WO*","[I'21)i0Yszx0W97,j%c","SjF[3C^M`rEa*7pzO$oR","X~%znx$+]j2Cm+j#I3Kv","h^2'0B85FxLN<PN\\+9k(","fH6DZwf'P5{kV`m\\%%Ew","Tf7jUW;3(rmdymiWSQXg","LG0b+r^}nK@gP`f@|G^\\","H(Wr;f0HBTYkdG~5ntd1","R~vnTHV||}WE9O&vkRBT","A|{9S&Xn&b=:Rm1QO@Me","S(;ZO7vm`MR4Lf~r3Ix9","Mwxb]wtL+X.f/L%KB96k","3W@Xw~ci,MkNnI|0(kA%","ukuzs8@i\\@g"]))) (a8 (n75 ["$'\\~MoBfpSgCZO&u/bc<","X@+^O({2Tyh/KBPn$y/q","&:[+C4FtU6%}]jP0#2s,","vAyw(Qc5PYaRNCIX<L{:",">Mt)9zBH~O&1dCn)[u3A","AcQ|5MTfIJr;:jepSt?A","wSRD[5o6GD2j;4nG~`{W","8z2jW|zphlBnU\\J_~jQf","oo])GwYw7;L]G+lQ\\xk2","E)NIF^z>F)Q^wb5wW_b;","GJx_2t]pV\\m{T$R7Lb}:","%bIowzW(jM9_#Q[2RYuf","`q'?*W&Sn@tvc|'y%,+k","^R,Po1V\\p`N3Z|s.BMx9","B}=0ex0V]hJR$uTYI/DD","1Qhb^~1R'24W\\cb#5%v'","F\\=30K?i~CDG4Jb|F6\\N","d3J,Ewwg^7&VSF5IJ%nD","O$Wt3J]tC<*(EZ:TYcU{","SiP>88D[R4$HYiJ19wCW",":Q3Vm?~sq8(qhoK$:jZG","MMQuJ.\\wY=gyL_hvK1sl","SZm2Bc8?8I\\au)iF?ZV.","2aeIl+MTc%zOrkr;R.w'","ILnQju/&;1krQjeF/2Wr","W(NtA'@;vIx^aZ`[}uBO","A6qycKhke'/^ydRciRSp","A#g12)m4+R]=&51s\\|DR","9%{/B:<6H5:{q+1sjx%L","}FoaoiBZ])}Q&Z*/Sry0","#@s}MSX.6h_%lK0BP:V}"]))) (a8 (n75 ["zkKp8SVK#3#bNp((/x6","I%(EN^]TW`%NrTQ_8._","AXlDm)K,j5i_U:~vqv{","f'k~]E+EJGNbEz5bQ]#","W'g@^:.K>v)}/(MMR;R",";YJ9(#jy*v.?sTGKP/a","pxR+Q&dW;{%U>KVe;#(","=O2zwF\\Z+hj>x4{lTb(","r[9yY5.Rl%sLPs#\\R8}","y\\ii16_g>h}5Nd^/L'd","#BCekRbM'lT@.)*"])))))))) (d 88 (a8 (n75 ["*4Lr`'Zp?vgTwF.U{{xu","+k\\@yb:Ib2/mfbP*>5</","3WY>Xq?h>6D#..t)yN]X","f&4w^ku}E.~+=H'4@'FQ",",IL%h}wQ^ZA;jWyk7(B7","?x<MU03Oaw`u&|_@U`%Q","C5&J4^\\~lHupnJR;"])) (d 22 (a8 (n75 ["$ObtP>S'UR<u4%O[/)Nu","gLkQDc'Jo,v|V~Ksz|_W",",.~1t#:upyiivpw.crh^","K]R999K(9Nu8YvN&n[4c",">N@y)[2mFU~)sM<Z3+NT","3g^i'qQB}h7382VkOeom","@}AP>tf])yy+dKS%{Cdx",":{F~,T]'AiT2//svQjo\\","}T=ZfGNe1wn&~_1A60Q@","Aj037A~T<BR,_<.,{rH7","R@CD7{)u_dW:@5?/B$q|","|0zQj3`;58c9$$Z/OP79","A053TIvz[=w,8e\\W<r#/","Ad}jGGW`l8>J/t/DT#H$",":KqtYeAzXyv\\A%bQwIU;","=T*o2l($v#spLp.\\pKSJ","BNhw4fvnAm5W9Go/k+\\5","}kv[H5U(Y.RjD7usD6Z:","R{~W3\\kIAxsM;f=B4fQm","32tTzE3uiPdH(UbU%)7H","C`rkP[H|#P~/e=__'*0t",">&]o70rbM(ST%*QFVL:W","3G*noty4It*Sx6PNE;#1","K@37K68Z4ZZQ0PRXekmp","ziqEFy_xIYOT@`wG{i&4","YEG]1ru(X%r{i=`n2'Ym","90Vqw^yDyFzc(Rs3e/4t","R<lq6DtiiEX\\*>Wp,=oA","htCDb@3e=je8QGCo#6I4","ebsj;LASnE<l\\9CC{(b,","%MtA9{u#_mj[+{I+ul6g","*qFUiUz>hJYjb~p6kYVh","B=^.2n_Jg<vyE0B|~G?e","jwc;y1hO1~pD02CdYWmn","eFng^4t9HZx:crBs8t`$","4Y$*6TcX.%`7UNPeUQVN","p5gJv@L76uSr&]BVqdK9","N<_3~q?bNet`(yBdvpPK","4,i%)Sej^(9K]C5z+RSG","q)ee+>noyP4N:J|n*v'}","#~Y:6xcf(c96xf)YktCg","'sYu^g*b+9YQDr_2?s{`","GRWcR2F@e7*Q{MA:GF)L",":Z3R#)*vAF3EjgB?=NDX","Z~#y7'dMPKV@(p%@b3|z","5Uil_pc<&F0VjcTFKpe*","(NI<TMt7|o{/d5l;PgZd","=fo~c>7]L|g0}Q;?8^Bp","2?MHvtGNA`*bU~nTzo1_","e^}6gbsRvAwm^(l:1wku","~1A;6/+RYgASZ6Nl9UGZ","`jmRA~0Y}hl}z')q*Q|+","./,+hgSW^m\\[&Z{t0/+=","E<2c,k3tH@?e|CbHC58e","Zj`oSu*}#''P7+[KzH[&","V_]{4rTK;e7&ZXl/){fH","j+'Ze%h,;r7l8OwSE|qh",",\\r4Ho+"])) (a8 (n75 ["$G+@Yx)A|%QNm}8i{tO)","6};5Z.s3@'IkEjy&e6\\w","?T.p@kxF[#7S*2e:o^s?","5%`lTpNUE2t#r$t3$Ur}","#56B2NB%UB&qp7{9GSH=","X6^OU[6/,Y_vJ4ww3on}","i}u$BRLTxjSF%zBf6j5X","SB=vj2XkmP19gBlL\\m%b","w/hWer&1=P={]}[:88;Q","(juTd0Ja_&UP0/p0S+An","BE1%eZqDmx6RT=9c6A(:","vy&h*7(zfDirzsq}b(j4","mlOm{oq]>bq}&bA8PYZ"])))))) h (by decide +kernel)
theorem qRF {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38:ℤ}
 (r0:xce x23 x12)
 (r1:x92 x23 x12)
 (r2:x85 x24 x12)
 (r3:J5r x24 x35 x23)
 (r4:J4V x24 x12 x35 x23)
 (r5:0<=x26)
 (r6:xK9 x26 x35 x12 x10)
 (r7:bZx x26 x35 x12 x10)
 (r8:xce x26 x18)
 (r9:x92 x26 x18)
 (r10:J6M x27 x23)
 (r11:J5N x27 x23 x10 x21)
 (r12:J6d x27 x23 x10 x21)
 (r13:x9g x28 x10)
 (r14:x9g x28 x27)
 (dk:J54 x28 x10 x27)
 (r16:0<=x29+x38+x4)
 (dP:0<=x29+x20+x5)
 (r18:J4x x29 x38 x4 x20 x5)
 (dF:J76 x30 x33 x38)
 (r20:0<=x30+x0+4*x5)
 (r21:J5y x30 x33 x38 x0 x5)
 (dI:J5n x20 x31)
 (r23:0<=x25)
 (r24:xK9 x25 x35 x12 x21)
 (r25:bZx x25 x35 x12 x21)
 (r26:xce x25 x13)
 (r27:x92 x25 x13)
 (r28:J5w x4 x5 x14)
 (r29:J4B x4 x5 x15)
 (e6:J7J x4 x5 x15)
 (r31:xcH x20 x16)
 (dV:xcH x10 x17)
 (r33:xb9 x10 x17)
 (e8:0<=x10)
 (r35:0<=x21)
 (e7:J4n x10 x21 x32 x36)
 (dW:xAz x10 x21 x32 x36)
 (dY:xcJ x35 x32 x19)
 (dD:x9j x35 x32 x19)
 (r40:0<=x23)
 (r41:x92 x23 x35)
 (d_:x_s x12 x22)
 (r43:0<=x36)
 (r44:xAC x36)
 (dQ:0<=x0)
 (dM:0<=1+(-1)*x0)
 (r47:0<=x38)
 (r48:xvq x32 x11 x0)
 (dN:xK7 x32 x11 x0)
 (r50:xcJ x3 x11 x20)
 (r51:x9j x3 x11 x20)
 (r52:x9j x24 x10 x4)
 (dO:xvw x32 x19 x10 x4 x18 x3)
 (r54:x9g x33 x28)
 (r55:x85 x33 x28)
 (dp:xKG x33 x5)
 (r57:J4p x34 x29)
 (dH:J5T x34 x30)
 (r59:0<=x19)
 (dU:0<=x20)
 (r61:x85 x0 x31)
 (ee:0<=x5+x22)
 (r63:J8Q x19 x23 x10 x3)
 (dL:0<=x37)
 (r65:J9A x7 x22 x10 x4)
 (r66:Ja9 x7 x22 x10 x4)
 (dX:xKI x6 x32 x19 x5 x10 x4)
 (r68:x_y x6 x32 x19 x5 x10 x4)
 (r69:xKF x9 x32 x19 x37 x10 x4)
 (r70:J6B x9 x32 x19 x37 x10 x4)
 (r71:x_o x7 x8)
 (dA:x_o x8 x7)
 (e9:xAB x7 x8)
 (r74:xgy x6 x9 x8)
 (r75:xgy x9 x6 x8)
 (r76:xgy x8 x6 x9)
 (r77:x85 x11 x1)
 (r78:0<=x1+x11)
 (dB:J8L x19 x4 x13 x1)
 (r80:J6k x4 x5 x14)
 (dT:0<=(-8)*x15+x2)
 (r82:J7b x1 x11 x19 x38 x20 x37)
 (r83:J8t x19 x38 x1 x11 x20 x37)
 (dZ:J8t x20 x37 x1 x11 x19 x38)
 (dS:x92 x20 x16)
 (r86:Ja6 x22 x34 x11 x17 x1 x5 x2)
 (r87:bZV x17)
 (e5:JfG x11 x1 x15)
 (r89:J6a x15)
 (r90:bZa x16)
 (dJ:(0<= -2+(-1)*x15+x12\/0<=1+x15+(-1)*x12))
 (r92:J7w x14 x15)
 (r93:Jfs x10 x21 x32 x36)
 (r94:J4Q x25 x13)
 (r95:J5W x17 x4)
 (dC:(0<=(-1)*x30+(-1)*x0+(-2)*x5+3*x34+x38+(-1)*x23\/0<= -1+x30+x0+2*x5+(-3)*x34+(-1)*x38+x23))
 (r97:JeS x5 x38 x23)
 (dK:J4r x14 x15)
 (r99:(0<= -1+(-1)*x12+(-1)*x5+(-1)*x13+(-1)*x11+(-1)*x19+x4\/0<=x12+x5+x13+x11+x19+(-1)*x4))
 (cU:J53 x18)
 (cT:J5W x36 x11)
 (di:(0<=(-1)*x23+x16+x38+x11+(-1)*x14+3*x15+x22\/0<= -1+x23+(-1)*x16+(-1)*x38+(-1)*x11+x14+(-3)*x15+(-1)*x22))
 (aA:(0<=x16+x12+x5+4*x15+x17+x1+(-1)*x19+(-1)*x38\/0<= -1+(-1)*x16+(-1)*x12+(-1)*x5+(-4)*x15+(-1)*x17+(-1)*x1+x19+x38))
 (bI:bZV x11)
 (dj:(0<=3+(-1)*x11+3*x5+x22+(-2)*x7+(-1)*x10+(-2)*x4+x6+(-1)*x19+(-1)*x1+2*x15+3*x34\/0<= -4+x11+(-3)*x5+(-1)*x22+2*x7+x10+2*x4+(-1)*x6+x19+x1+(-2)*x15+(-3)*x34))
 (cZ:(0<=1+(-1)*x4+x5+x14+x12+3*x15\/0<= -2+x4+(-1)*x5+(-1)*x14+(-1)*x12+(-3)*x15))
 (bG:(0<=3+x32+(-2)*x11+3*x5+x22+(-1)*x7+(-1)*x10+(-2)*x4+(-2)*x1+4*x15+2*x34\/0<= -4+(-1)*x32+2*x11+(-3)*x5+(-1)*x22+x7+x10+2*x4+2*x1+(-4)*x15+(-2)*x34))
 (bH:(0<=(-1)*x10+2*x17+(-1)*x32+x15+(-1)*x16\/0<= -1+x10+(-2)*x17+x32+(-1)*x15+x16))
 (cW:(0<= -1+x32+(-1)*x11+3*x5+x7+x10+2*x4+(-2)*x1+4*x15+2*x34\/0<=(-1)*x32+x11+(-3)*x5+(-1)*x7+(-1)*x10+(-2)*x4+2*x1+(-4)*x15+(-2)*x34))
 (bJ:(0<=2+x16+(-2)*x10+2*x12+(-2)*x32+2*x11+x0+(-2)*x3+(-1)*x5+(-1)*x7+(-2)*x4+(-1)*x19+x15\/0<= -3+(-1)*x16+2*x10+(-2)*x12+2*x32+(-2)*x11+(-1)*x0+2*x3+x5+x7+2*x4+x19+(-1)*x15))
 (cV:(0<=4+(-1)*x20+x16+(-1)*x10+(-1)*x17+2*x12+(-1)*x0+(-1)*x32+(-1)*x5+x37+(-1)*x7+(-2)*x4+(-2)*x19+(-1)*x1+3*x15\/0<= -5+x20+(-1)*x16+x10+x17+(-2)*x12+x0+x32+x5+(-1)*x37+x7+2*x4+2*x19+x1+(-3)*x15))
 (bF:(0<=(-1)*x25+(-1)*x21+x32+x11+x20+x37+x4+(-1)*x1+(-3)*x14+2*x15+x34\/0<= -1+x25+x21+(-1)*x32+(-1)*x11+(-1)*x20+(-1)*x37+(-1)*x4+x1+3*x14+(-2)*x15+(-1)*x34))
 (cS:(0<=4+(-3)*x23+(-2)*x12+(-1)*x25+(-1)*x21+(-3)*x4+(-4)*x5+2*x14+2*x20+2*x16+(-1)*x10+(-1)*x17+2*x11+(-1)*x3+x22+(-2)*x7+(-1)*x1+x15+2*x37\/0<= -5+3*x23+2*x12+x25+x21+3*x4+4*x5+(-2)*x14+(-2)*x20+(-2)*x16+x10+x17+(-2)*x11+x3+(-1)*x22+2*x7+x1+(-1)*x15+(-2)*x37))
 (c_:(0<= -1+x14+(-1)*x19+x12+(-1)*x0+(-1)*x3\/0<=(-1)*x14+x19+(-1)*x12+x0+x3))
 (bK:(0<=2*x12+(-1)*x22+(-1)*x3+x11+x0+(-1)*x10+(-1)*x32+(-1)*x5+(-1)*x14+(-1)*x15\/0<= -1+(-2)*x12+x22+x3+(-1)*x11+(-1)*x0+x10+x32+x5+x14+x15))
 : False:=by
 have r:present (jYk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38) u5C:=⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨dk,r16⟩⟩,⟨⟨dP,r18⟩,⟨dF,r20⟩⟩⟩,⟨⟨⟨r21,dI⟩,⟨r23,r24⟩⟩,⟨⟨r25,r26⟩,⟨r27,r28⟩⟩⟩⟩⟩,⟨⟨⟨⟨r29,⟨e6,r31⟩⟩,⟨⟨dV,r33⟩,⟨e8,r35⟩⟩⟩,⟨⟨e7,⟨dW,dY⟩⟩,⟨⟨dD,r40⟩,⟨r41,d_⟩⟩⟩⟩,⟨⟨⟨r43,⟨r44,dQ⟩⟩,⟨⟨dM,r47⟩,⟨r48,dN⟩⟩⟩,⟨⟨⟨r50,r51⟩,⟨r52,dO⟩⟩,⟨⟨r54,r55⟩,⟨dp,r57⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨dH,⟨r59,dU⟩⟩,⟨⟨r61,ee⟩,⟨r63,dL⟩⟩⟩,⟨⟨r65,⟨r66,dX⟩⟩,⟨⟨r68,r69⟩,⟨r70,r71⟩⟩⟩⟩,⟨⟨⟨dA,⟨e9,r74⟩⟩,⟨⟨r75,r76⟩,⟨r77,r78⟩⟩⟩,⟨⟨⟨dB,r80⟩,⟨dT,r82⟩⟩,⟨⟨r83,dZ⟩,⟨dS,r86⟩⟩⟩⟩⟩,⟨⟨⟨⟨r87,⟨e5,r89⟩⟩,⟨⟨r90,dJ⟩,⟨r92,r93⟩⟩⟩,⟨⟨r94,⟨r95,dC⟩⟩,⟨⟨r97,dK⟩,⟨r99,cU⟩⟩⟩⟩,⟨⟨⟨cT,⟨di,aA⟩⟩,⟨⟨bI,dj⟩,⟨cZ,bG⟩⟩⟩,⟨⟨⟨bH,cW⟩,⟨bJ,cV⟩⟩,⟨⟨bF,cS⟩,⟨c_,bK⟩⟩⟩⟩⟩⟩⟩
 exact (bk 74 bu (bk 87 bx (bk 93 bA (bk 57 bB (bk 94 bC (bk 98 bD bE)))))) (load r)
private def ai:=tree85 d (fun i=>[JBY,JBZ,bX,bY,aB,aY,bZ,b_,c9,cg,ch,ci,aZ,cj,cm,cq,cs,cv,a_,cw,cx,cy,cB,cF].getD i JBY) (fun i=>[(uIE),((fun t=>jU (t%268435456) (t >>> 28))),(uA),(uW),(uS4),(uKz),(uMe),(uFA),(uWU),(uAo),(uDX),(uQc),(uCP),(uAd),(uPw),(uEz),(uU7),(uAj),(uBW),(uF7),(uEA),(uPs),(uCD),(uLd),(uCB),(uAt),(uZc),(uHx),(uC8),(uF3),(uJV),(uYX),(uJ0),(uSF),(uNg),(uKw),(uBh),(uZV),(uAe),(uAJ),(uN8),(uMK),(uA3),(uAG),(uNp),(uMA),(uZy),(uDL),(uAS),(uQl),(uQv),(uCX),(uCW),(uDS),(uDs),(uZQ),(uKr),(uI7),(uL7),(uE9),(uIe),(uB4),(uCC),(uNq),(uNE),(uQh),(uKA),(uS2),(uWX),(uKl),(uEj),(uGW),(uA5),(uC0),(uOM),(uIG),(uMb),(uSj),(uBK),(uBx),(uSO),(uEO),(uCH),(s 3 9 32),(uCJ),(uA9),(uMU),(uOa),(uY2),(uHW),(uD1),(uKh),(uSE),(ubB),(uJY),(uGv),(uCw),(uAv),(uJf),(uEh),(uZM),(uCm),(uWW),(uEB),(uDt),(uMc),(uF4),(uCG),(uBX),(uRA),(uD6),(uNH),(uAX),(uSU),(uQu),(uMg),(uOk),(uEL),(uFl),(uDO)].getD i (uIE)) (uIE) 7 5 7
theorem qRG {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35:ℤ}
 (r0:xce x19 x8)
 (r1:x92 x19 x8)
 (r2:x85 x20 x8)
 (r3:J5r x20 x32 x19)
 (r4:J4V x20 x8 x32 x19)
 (r5:0<=x22)
 (r6:xK9 x22 x32 x8 x6)
 (r7:bZx x22 x32 x8 x6)
 (r8:xce x22 x14)
 (r9:x92 x22 x14)
 (r10:J5U x23 x19)
 (r11:J6i x23 x19 x6 x17)
 (r12:J5H x23 x19 x6 x17)
 (r13:x9g x24 x23)
 (r14:J5I x24 x6 x23)
 (aA:0<=x25+x16+x5)
 (r16:J4x x25 x35 x4 x16 x5)
 (cZ:J76 x26 x30 x35)
 (r18:0<=x26+x0+4*x5)
 (bJ:J5y x26 x30 x35 x0 x5)
 (r20:J5d x15 x27)
 (r21:J5n x16 x28)
 (cS:0<=x21)
 (r23:J95 x21 x32 x8 x17)
 (r24:xce x21 x9)
 (r25:x92 x21 x9)
 (r26:J5w x4 x5 x10)
 (r27:J7J x4 x5 x11)
 (r28:xcH x16 x12)
 (r29:xcH x6 x13)
 (dI:xb9 x6 x13)
 (r31:0<=x6)
 (dp:0<=1+x17)
 (r33:J4n x6 x17 x29 x33)
 (dK:xAz x6 x17 x29 x33)
 (r35:xcJ x32 x29 x15)
 (dJ:x9j x32 x29 x15)
 (dA:0<=x19)
 (dC:x92 x19 x32)
 (bI:J5F x8 x18)
 (r40:0<=x33)
 (r41:xAC x33)
 (dF:0<=x0)
 (r43:0<=1+(-1)*x0)
 (r44:0<=x35)
 (c_:xvq x29 x7 x0)
 (cU:xK7 x29 x7 x0)
 (r47:xcJ x3 x7 x16)
 (r48:x9j x3 x7 x16)
 (cV:x_A x20 x6 x4)
 (r50:xvw x29 x15 x6 x4 x14 x3)
 (r51:x9g x30 x24)
 (r52:x85 x30 x24)
 (cW:xKG x30 x5)
 (r54:J4p x31 x25)
 (r55:J5T x31 x26)
 (bF:0<=x15)
 (r57:0<=x16)
 (bK:x9g x33 x27)
 (r59:x85 x0 x28)
 (dk:0<=3+x5+x18)
 (r61:J6A x15 x19 x6 x3)
 (dM:0<=x34)
 (r63:x85 x7 x1)
 (cT:0<=x1+x7)
 (r65:0<=1+(-1)*x15+x4+x9+x1)
 (r66:J6k x4 x5 x10)
 (dB:0<=(-8)*x11+x2)
 (r68:J7b x1 x7 x15 x35 x16 x34)
 (r69:x92 x16 x12)
 (r70:JcF x18 x31 x7 x13 x1 x5 x2)
 (r71:J6a x11)
 (bG:bZV x13)
 (dL:JdI x8 x11)
 (r74:(0<=(-1)*x8+x21+(-2)*x9+x7+(-1)*x1+x15+(-1)*x10+x11\/0<= -1+x8+(-1)*x21+2*x9+(-1)*x7+x1+(-1)*x15+x10+(-1)*x11))
 (r75:J53 x9)
 (r76:bZa x12)
 (r77:Jfl x7 x1 x10 x11)
 (r78:(0<=(-1)*x4+x5+3*x10+x11\/0<= -1+x4+(-1)*x5+(-3)*x10+(-1)*x11))
 (bH:(0<=2+(-1)*x19+(-1)*x32+2*x16+x29+x15+x18+x34+6*x11+x13\/0<= -3+x19+x32+(-2)*x16+(-1)*x29+(-1)*x15+(-1)*x18+(-1)*x34+(-6)*x11+(-1)*x13))
 (r80:Jbz x4 x5 x11 x10)
 (dj:Jdx x6 x13 x29)
 (r82:(0<= -6+(-1)*x32+(-1)*x15+(-3)*x19+x8+(-1)*x18+(-1)*x7+(-4)*x5+x11\/0<=5+x32+x15+3*x19+(-1)*x8+x18+x7+4*x5+(-1)*x11))
 (r83:(0<=4+x12+(-1)*x32+x18+x35+6*x11+x13+x5\/0<= -5+(-1)*x12+x32+(-1)*x18+(-1)*x35+(-6)*x11+(-1)*x13+(-1)*x5))
 (dD:(0<=4+(-1)*x8+x12+x35+x5+x18+7*x11+x13\/0<= -5+x8+(-1)*x12+(-1)*x35+(-1)*x5+(-1)*x18+(-7)*x11+(-1)*x13))
 (di:JdF x8 x5 x10)
 (r86:J4r x3 x11)
 (r87:(0<= -1+(-1)*x22+(-1)*x6+x14+x21+(-1)*x9+x29+x33\/0<=x22+x6+(-1)*x14+(-1)*x21+x9+(-1)*x29+(-1)*x33))
 (dH:Jfw x19 x8 x7 x13 x3)
 (r89:J4Q x22 x14)
 (r90:(0<= -3+(-2)*x19+(-2)*x8+(-1)*x4+(-3)*x5+2*x10+(-1)*x13+(-1)*x32+(-1)*x29+(-1)*x15+x7+x0+(-1)*x16+x11\/0<=2+2*x19+2*x8+x4+3*x5+(-2)*x10+x13+x32+x29+x15+(-1)*x7+(-1)*x0+x16+(-1)*x11))
 : False:=by
 exact Gap74.uci (jYQ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35)
  (b 45 (b 22 (b 11 (b 5 (b 2 V1G (b 3 yEZ (b 4 (l (q (a (a jVl jV3) jVi))) (l (o yF0 (q (a (a jVS jV5) jVh))))))) (b 8 (b 6 Jhs (b 7 (l (q (a (a (a jVO jV5) (v 8)) (v 6)))) (l (o Ji7 (q (a (a (a jVb jV3) jVA) jVQ)))))) (b 9 yz0 (b 10 (l (q (a jVb Jg9))) (l (q (a Jrj Jnf))))))) (b 16 (b 13 (b 12 (l (q V2b)) (l V2c)) (b 14 yFl (b 15 (l V2d) (l (q yOL))))) (b 19 (b 17 (l (o (q (a (a jV9 JfV) jVY)) yOM)) (b 18 (l (q (a (a jVV jVy) (m 4 xed)))) (l V1M))) (b 20 (l (o (q (a (a jVs jVa) JRN)) (q yON))) (b 21 (l (o Jjh JYt)) (l (o JPS JiN))))))) (b 33 (b 27 (b 24 (b 23 Jia (l (o Jis (q (a (a (a JnO jV3) jVA) jVg))))) (b 25 (l yOO) (b 26 (l (q yNA)) (l (q (a Jj3 Jkj)))))) (b 30 (b 28 (l (q (a yLt Jof))) (b 29 (l (q (a jVc JfX))) yF3)) (b 31 yyP (b 32 Jle JS0)))) (b 39 (b 36 (b 34 (l (q (a (a yO4 Ji9) jV4))) (b 35 (l (q (a (a yF4 JhF) jV0))) (l (q (a ywj Jg5))))) (b 37 (l (q (a ywk Jg2))) (b 38 Jh9 (l (q (a jVi Jj6)))))) (b 42 (b 40 (l V2e) (b 41 Ji5 yBF)) (b 43 JgS (b 44 Jh6 Jkk)))))) (b 68 (b 56 (b 50 (b 47 (b 46 (l V29) (l V2a)) (b 48 V1O (b 49 yyQ (l (q V2f))))) (b 53 (b 51 (l (q (a (a (a (a (a jVw jVo) (v 6)) (v 4)) jVK) (v 3)))) (b 52 (l (q (a jVa jVp))) (l (q yOg)))) (b 54 (l (q (a JnL Jin))) (b 55 (l (o Jic (q (a jV1 jVv)))) (l (o Jic (q (a JQt jVV)))))))) (b 62 (b 59 (b 57 Jn1 (b 58 Jim (l (q (a jV0 jVm))))) (b 60 (l yYv) (b 61 (l (q (a yXq jVZ))) (l yOP)))) (b 65 (b 63 JoF (b 64 yz3 yz4)) (b 66 (l (q V2g)) (b 67 (l (q (a Jl9 Jj5))) (l (q (a Jrw (v 2))))))))) (b 79 (b 73 (b 70 (b 69 (l (o (q (a JZy JjT)) (q (a yF6 Jij)))) (l (q (a jVr Jck)))) (b 71 (l (q (a (a (a (a (a (a (a JgY Jgo) jVt) jVF) Jga) jVe) JgC) jVH))) (b 72 (l JZD) JjK))) (b 76 (b 74 (l (o (q (a JnZ jVJ)) (q (a JiX jVG)))) (b 75 (l (o (q (a (a (a (a (a (a (a jVA jVW) xKA) (v 7)) jVe) jVM) jVD) jVG)) (q (a (a (a (a (a (a (a JhB jVx) jV6) jVF) (v 1)) jVo) jVB) jVJ)))) (l yyN))) (b 77 Ji1 (b 78 (l (o (q (a (a (a (v 7) jVe) jVD) jVG)) (q (a (a (a ywz (v 1)) jVB) jVJ)))) (l (o (q (a (a Jl9 Jrq) jVG)) (q (a (a yxc JSc) jVJ)))))))) (b 85 (b 82 (b 80 (l (o (q (a (a (a (a (a (a (a (a JRv jV5) Jgc) jVd) jVM) jVZ) x8P) Jlf) jVL)) (q (a (a (a (a (a (a (a (a yC2 jV3) Jgj) jVw) jVo) jVn) JfY) JQz) jVk)))) (b 81 (l (o (q (a (a yEl xhL) JSc)) (q (a (a yEm xnV) Jrq)))) (l (o (q (a (a yC0 jVk) jVw)) (q (a (a Jl7 jVL) jVd)))))) (b 83 (l (o (q (a (a (a (a (a (a (a (a Jh4 jV5) jVo) Jrf) (v 8)) jVn) jVF) Jkb) jVG)) (q (a (a (a (a (a (a (a (a (k 5) jV3) jVM) Js9) jVA) jVZ) (v 7)) Jin) jVJ)))) (b 84 (l (o (q (a (a (a (a (a (a (a (k 4) jVI) jV5) jVZ) xed) Jlf) jVL) (v 5))) (q (a (a (a (a (a (a (a JgO jVN) jV3) jVn) JfV) JQz) jVk) jVE)))) (l (o (q (a (a (a (a (a (a (a (k 4) jVA) jVI) xed) (v 5)) jVZ) (m 7 jVG)) jVL)) (q (a (a (a (a (a (a (a JgO (v 8)) jVN) JfV) jVE) jVn) yFa) jVk))))))) (b 88 (b 86 (l (o (q (a (a Jhr jVE) Jar)) (q (a (a (v 8) (v 5)) JfS)))) (b 87 (l (o (q (a jVP xnV)) (q (a JRP xhL)))) (l (o (q (a (a (a (a (a (a JiO jVQ) jVK) jVW) jVC) jVd) jV0)) (q (a (a (a (a (a (a jVO (v 6)) jVq) jVx) (v 9)) jVw) jV4)))))) (b 89 (l (o (q (a (a (a (a JjY jVA) jVF) jVk) jVP)) (q (a (a (a yDN (v 7)) jVL) (v 3))))) (b 90 (l V2h) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a Jg7 JgB) xKD) jVY) Jla) JfS) jVk) jV5) jVw) jVo) (v 7)) (v 0)) jVr) jVG)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (k 2) Jgu) xcf) (v 4)) Jni) Jar) jVL) jV3) jVd) jVM) jVF) jVj) jVc) jVJ)))))))))))
  (d 54 (ai (n75 ["ix`^zSlqJ:U6%V\\?j","=A\\0ukO=vZD`ynCN2","'$@FtC9w3{Ej]q5#3","U?5xcbu)5=5+Z2:P{"])) (d 72 (uA 0xa8405e) (d 21 (d 76 (uA 0x866f55) (d 73 (d 55 (ai (n75 ["&J^A,LI'qMRpe%P2K","i2MnQg3B1oYHk<Zz\\","?E#F4VZpGj2rKt<"])) (d 4 (ai (n75 ["cS&a$U[|fju6Uq0\\zbh%","@.+(n(:I50(HjSc:JR60","~%n6q#[LBU<@#)eUtJ*F","$B)'54|YCd%(61j^o$V2","X?,rI,_+j*}}=)z6c[c>","e:nGX@ch;3n4efbd?Mj3","^&),,6s2YEObFdDbx>wV","bd*.U?G]C?0*O(lI{g&Q","J19m$J\\n6R>y3EuX^uXq",";<)H<l$>oVJXB`HP9sH~","RJ?ARSheaNf=Sh7L79s~","4V&QF`v>OFv1Hcb*0@Be","9t75YO')Pp]kTO=jl6/r","4.Tz<A@YuaH~65ni(MZ3","G?rDKC~>Aq,={2@f[ATT","QO0S?(vc<+3HHA\\N=Z,6","+}rrx)V>S4A>{SEaA9vp","G(fm=O0`Xo*X>w8=0vw8","LkH$9*^qs`[ODG2pk#Z~","C?K0E.hlz=$MT_*COH{F","W,hpyo>k.n3sngQ3f@;;","|w3HCPWHw+e(x9gmCQf~","A#ZtMZt\\4AQl7jJ@G+WW","ng9dE@L7}EP$8Q|h[Wh\\","{9yaoOW(vd5qBXf:BwXB","C/.MUbppwKjRfkvOS1<o","`Q#Ux(_8rSs%3*eHu9gy","OO$7/>4W,zK&3g^p"])) (ai (n75 ["3L[ouNvzu3&;oUc~mEw#","'umM4^4L]uN/Ia|Y6?;2",",T|(wg]EbAh\\(#8AYbXF","J;H><QU@p=%T.%S]S>LF","$(RpsD0E,w;jDt@ZRUu[","Qy/(80?MQ>,vg{5DsX7d","XjZ&fViJ]l@C~&2*<)Qw","'5;mlt/H}a?3U'})'4j$","u/QMwB<1hn@{~G\\yQE51","}1zp5%a%_~\\zPQd.i)*X","L*~tA+>1k$DlOY]e(f{p","UY{7@XM7orR9,SBRZJh\\","C+yLY=wJ@Nv/TLlw1l;.","&g`RjS4(AhkjN[`omx?P","uF]~rflAf\\lza6}R#g<2","ui*%w8iUAoLiKl;p`*k<","r;C+X|1s@#C=:L%Kjv\\~","B4T{M4mzV%Bx@'5Lp(=R",">RWT'>Kq)P8)]/w4Vy]%",":O+HXt}=YbWG1l|O7lmK","|/JHMaCO2=Uch+'\\w5eL","WlYxQ:#/x+]RC@1X`V~b","h3Uufm]WU+$FpMm$XZ~+","#xH_9.~Agj6GNll@&:xj","G&%1,x2,xOH&@SmDxL/H","1g/p%0ogq$dX&sA&*#PQ","v=J8U4Qmoj&/;`H7]Iq|","'ThlnZI2vN=t1|'bLcx#","Vwrpqqr_DC,saD4%DO3]","[76w}=464pVU*j%[#/F<","?f0_:],G|1i]Cfv9}7gu","=u.h7\\}2&ajt3wjy$)25","@js*$lY@Qf4~3#}Iium}","{yrkG7bH(Wm((Ci>*qty","~#K#Z*0p)QF&i|;TH;#i","jKNSR}*(gLHuXon?$Kh:","B|m)]n'^UHyuxlTYsm|A","wn[zarmj$tVu~th1VO=B","k8y]>``wwG=1\\]@#/uot","9U$sS'0uY\\03brd20Uop","2Ce;qPp`xG`k/;@n=GW_","M<Zhl)g*>CG~O\\.\\Cxnb","\\Vatl7{(w5bq}G~/KE}R","o=Q|p\\TZ+6)cU3}_TOJf","S.5Vo$S[3KZ\\W^nwy8%[","q>PeCHvM\\xj;mv(W.DLw","q;.cQV+\\afbm[9=snG#g","Fr+25?>"])))) (ai (n75 ["_;0aGnJ7nM\\zHazG(pI;","vmiHNNP[xYUVIk}5_Tkb","X[7$%7\\Ap6?3$6ccC%WP","'~8B{?qA/M+s@uM$<{18","&8N]bck^Ihc{$#6JLI0&","QJTu1m&eE`3h_:7,)Cy>","Lp&xwXU?^.@U0Gjj^V)c","#\\;BR)@)'TPxxo~wR$VG","cpV6HDg1K%{fB$omojdK","m|)tX&I{au5@P.bu$+?v","L=C@N2dzWT85|#LKM2c,","n85;gxD]ph&#gbyg#{W>","mC9B=8Ht9{A6\\={W2lFT","pzP4V|H_Q'H|HBCI_#s_","gJWbo@<7sf?U;'L.'dy%","<X]R)lA%"])))) (d 80 aB (d 77 (ai (n75 ["J0u1>?GJRvoUF1tvkX/o","S?Te=\\zbs_j%\\c(5T&zj","KQG~6Dto('8osTVZcgy%","U?tBX4`D{*RCClT;DEr[","VZ];dW8ay8G<}lIE$"])) (d 81 aY (d 4 (d 68 (ai (n75 ["(5%0y(ue{$ScA|8EbLUa","uG?w4Clq3UN0e2s:gWk&","OFg12j}XMsD.K+5QRV[F","ZW}Qb<)5LX52b_k\\D%\\i","@;=)nGI1J*CC\\OlSLg&y","<Ru7L+cgQS[lU$vGur0^","Uw.Cti`t7Hb7(kkG8q`l","<(,TZe3&>'Q0(8t,<Y4>","a(cSBPn<ZHE/PHwg[$N&","T)4l*7c6#rL2wL);W'o|","VCR*~'<P@kFtJX'?q*:=","`P~v2mW@aH4=|QD+X''g","Rf_S>uWY]`(w`Lx|]h.+","&=$pdO?9rjh#rJidlZ:v","=siIgE1?z96|x#eI'+c5","3ylf*;L[IK))bVx3UNPa","|*WR.>wknXGtmNH_m{b{",".J@NY#ywp2ykUO<%/Qm~",":D@IgYtKYMFR=3Hg0vV}","s_PhkGJ,\\%fvwo?z<VUE","27~4;na]Y}=,P&j2Qy&(","Z<l,b=Z.r81F|q~$<NEd","p]VY8"])) (ai (n75 ["$4G[?@zr6N9SSnU+I8z1","1=Jq@8=bwxw>`xh2t.{4",".E;{7#z,`3b'6*q/Li2d",".vBDKyW&\\I.Hc&yghrY=","3cN;I6`(9gdi+5'H/5a%","(,#HuCLQ1vD#i%jT86A/","lkyQ~HP{XUg=niDxjYkL","&2mUpT2n`fgSZyqJ\\w,J",")vidwTW.Qo+tZ\\X+{hR@","T9DWmttZr;0OZ):mhB;1","}IR}J{,756fsxtC1Ypux","ocm=8/I@z;.aF_o2/u]o","t2M&1t7M+|;11K0((~VJ","y*/mtp@LKMTG4HTpSfZ4","uk?5$b@u.JW)mzda>90x","[7$f>'?nGm|3j0ZM1kcz","`y+^JQH'Si[:InZ5;nED","Rhk1.V%g>A6ne3L~r&.K","Q}Zz`SV@?>ciaVqy*3?i","mXc|;w$Mh>Kg/eeGz.O\\","2sYyAud@V}tVRgfN@XRJ","KwQ<76}y1P'5:J$~]`ry","lMZ0Orhw{;]XA#@,^=^y","|P$9yoTcYd]54l<,2uTy","`*Gil[+Y0[J$eQGmc(dD","coLhjXHNm>jZ*2l,ZL>.",":IQ`yWo]B+b1q(cA[6x$","m`}mF^]R\\K?B%=*YAcj>","~8R<uR&xH39>ulE7ZQq7","G{pcI3G=o}`5&}LyJ&7L","O+i'I&7lYfH+}h'X5ZQB","{DW$|0{YBYhAS^]3Du1e",">:a8M0^Cc2=G|x&0j>qo","R$ryo1u<A3>'H`b'@e>P","X6Mu#(5r;l&{I4+hp/E,","p3~#&t"]))) (d 88 (d 61 (uW 0x4f4a8141894047214e5321) a_) (d 87 (d 83 (ai (n75 ["750I?C%qc$<WJE;:.vgY","wOZ~tCZ)v3q2E{=y5wXF","Bfc|>cYQk}R{XUwCtz~f","/l0r_)@NO2x9x?mXkMuN","\\=P5+Q$t6m^.Em7qFQ02","<GPK/sqbE4l>uv?OK.a}","Ib9q_jn&b|f:C/5'j0(N","z+ZNC~E&EP7,x.hRGft3","S^m,y;G'~FVFatlg1XaP",";ekSw<>1ue9*cL(NFLjK",";gxC@Q;/4)[]pyZDB}8:","4GVT?Xq,SQQj\\Ze\\[\\\\W","iTV,M:|je^1UqO9$pL\\U",";@A;<2pGn6[OQ\\>/*Bu<","ila&@D.T+WDT&KI5@5}L",">gUTSYG9qnAM&7UT|+z)",",xU*p*`p{|];|,Egd4bm","(Epp1*1.'$c#Ml:y9Oj9","0RIddw`OQF]p,s3_vFG~","efN8,4@[|fu$0>ff/%w`","WaYRevi,8~BSX>@u9d]@","hnu&1xXcQ,XXaDt#a'zg","nK}To$n$R,SE~`J^@/jY","YFW3>Ar0o~8{HNO24hA>","/Be\\|CT=$&$(|H2EX77,","|pM^?=WaCJ1bnd&+<&&3","T&u;sgdg58bxzAw8qCQ'","c>DY:E9q_.:|jsXTdTi?","(0)z1]7(;<wtk6Il5Qpg","Uvq4q|>^p@{3Z6l{9k<D",".$=U{.B3}~M@,Wns~\\Vn","09X]=8VsJ%pzs}})1>$H","F<.m,myEfMF.z[{6cvFl","Y$O|&Ge;P/Qo:vcGS2Bb","hBK7DG/0*pY@RCECI@xN","bu8/9W(F},P|.(674'r9","&bL\\mA]p}OptAYpg^6Si","gWpnDEYIB)$QE#7Sf,y}","z@A;QY7*0V.GunoDx,D?","N0Yhl4|^p&MXhY^swd=L","nF0`U/K"])) (ai (n75 [")1Q|jg,U&7QCJ4/gO>9Z","Y5Lt&V2(R($U>s1[.Mbg","e`be927mOM}*)qCo@R_b","\\E?1]<iPt~i_X#\\>q(pj","`^K?Gnd<>XkoA['ynUeC","xR@dklDt>x74vE[Os+V[","uI0nK/J?Q#K~{#OO:2>E","XO((X`a8o~Lj4IM)SPq`","ah:zhp'MLsuRet0R9$>n","t5$BbM}x[2suR[_64=oi","2.9tZEzi+9/\\$3.2tN#m","R{2W+yjAy#\\2UVtpzh})","C)X(lVe=V44vw(\\3tKza","h}.@'mYj#N0>T<>*Dtm8","=P%Z,,vVob|=A9{m4Q6T","2lD5O'K0[j?#mC|#AQ()","Y;GUV41[pBe]C==+Geq)","U%eyK[aj;6~_*T3eDKQ3","{_}N+IwWREPgWMqt&gc'","*vT>F5uF?tQ$w)WC,hqD","a/USCVGaE`FD|AMk+Cje","#1_r\\'ze5}GG_xFWC6s=","NOuu60o)oFFy7i+RiU5z","8IvZJ^Jy53t$%n#7k$24","N=Nc#V|blz*[U9`Gc.<Y","EPGICfyc9*Y?mK6L.sm>","Gv285BOBeiqN1sfe\\>=+","WwER;*C#@)NxW3ggcDRV","9@,m?.UIA>n>,53?;wm&","vMaGVd.6aG}z@h;$}T##","vA&a#~#p9{=M=w1DG|&'","Wg9}edodi]FnHymi}<{m","WJl:qzw{.3j*(X6XOSXi","]tn%ON?Kqo4IWkJgbJ*}","op9|h>(,T_d*0Ij<#Jh*","v7ZO{5W:n&~~<*q>X`1f","GYmP+qyr?$)QkxxvOb)c","k@p^sb~ryrN&iv/t[Fvi","&t^R6H4}f',73cqk(>~]","Gv*?%IFi$,6ca<7w\\WXr","GM[_C:D<15ft~[H^r21W","g>+fV):avt)>vCb31*|s","EbD`u*F^Nkc/y7[^@wLk","N%Vq(ZO+9^jG_5ulap8=","C$3/_99sC}YCy,3?9b&#",",X9/#7#x)O$5`;>zY*oV","_e>rEj3MXTf_^N&wNURg","u%m)&V*_Q$sZ6Nje7CPu","vZR}c.%(VrO},dL5czM{","l69Rro?YCuoP1DrkgZ(^","LX#zirc*V"]))) (ai (n75 [",$U?E,Jvu?*?k{.s(gmF","[jqB5uF:BU^TW(%+Y%gx","jbO<iwljb4Gw1;_V~3li","5YuvE17oF|wnRcWp4x51","yKD?T+U9O]NRHVm\\jrV5","RgrX[o67P{}Sr?'$/}a*","QAuY;:.Yw2x<9iTCdcL\\","zA%*{o~%Z}6[|IK>rV+K","+no<Zo\\)2~1N[X9VcG`.","|ulaC8^N$u65kWHN/fpx","q$t;=Z=,&F?|0*sH|p+m","L)fkiqWvW;]Nui+pR[nO","K&TKMOmTuwS4`3w=w|V^","OUdxZ3B*'&pxtE[rMZ:w","_'j73>`dH5xuUa%eA|NI","iW@.R;B,BViK7a@0HO+S","&F`p)kASs@%DEQL)^w?D","0OAr;N%pl]*UW'3][@+p","/PG8/fAKNMBT&tIKVgNH","i^+ow6qG)Agca<F7;.@h","E;|>(=MMKbHf;(DGuPn7","L+lV38At/342.wtOLxij","61V.\\}+XMYCR[&?R7h}Q","~REe)?W_nUV}X{rMz.qy","uF]^{9OI+x(2DJKu2'_Q","78@fpd@ROg[+34_5$/P*","dsBFiZ2}RJIEtIGD^WsZ","0m$/Gd]tT,X[pZ:Ai^T2","aMV$hJ`fjnHMb8CcW1:p","x13=F*h_K~'kz)~KCQ`.","d%KUXDIq{P+kw<bU,l|l","~j*L2d.+P|krldzsp[NY","m<>KYs~e)S.13a@Bl`ti","G[bwv7X@2wGhDxH}PxF%","TBcQ^;s:`^/Cf0;CAYlz","8#_E%nYAkc~6nZPl\\mG6","^ph7,\\3m,,0UzY&e]f&$","UAQM\\3eghWS^OCn4W>lO","Hpi+D*ailWrn6so+.7DA","PS$B@1~So+R*EOLw1EH|","zF4uU5BipxD8HS;:_(OA","Ajr+%,MX~X3F=0h%%]0/","bf9/Po1f1CM6Jt|5RKBa","j8E,&.X:r#El.StYhfI*","JjA.1&t{N8B;m]Un;2m$","'&4N5FlLz'ChvB`Aeqe`","*8'cXo;TxYEv2=T7ahFm","p/GOtMqLBDe:9^3$;'bG","/ONc{4>GX,Xbr8Vj9e4*","</px#;Z<a)w|(=%`[g=7","GM:Xx9E8/8jj,YKucT%#","T+d(YIkd6JS@n|'wYgY&","EEdp|};+GgbIGy>)+0K3","5XoiJfKNPDD4iVx7?sF\\","~lS@z\\a=akK#2?={_1{q","<7m`E'SU8ooa+1;D<H]R","L@'P_ot/u$xgFtY3K]Qb","[y;al^+~'mNmCZD.]i{f","\\^9d=id?mds41v$4E#{C","3z(Q*|i&|7^v)GDdes3=","m<m24$\\4wJNw0J[N6_E)","~h4*>JQee|0]P_Rz*[M)","#)o:gx$S8,|Z+=ujj]Jl","D5SvuKzK@jJ(:M{'$YI7","c)>Vic[;%/b|9_XqZHEa","@:I;*u_bSUjTQA\\6MBF'","tx$w0+40*4D3TL\\VZ`\\L","{p@*vM,zw,Pg&F;w0bIr","HEiN'Cw?E[3KU[s*V}m.","uL.w1|o0#mj{dSp0jMsG","/Bm5.+oZ%|.3Us\\/cHxJ","E{}9,YoAqtuiixIJfTYd","Bv;'B:K5DT8z2W5o:'K`","4w/jd=0#H9R9P@d5Os.L","1J`r$3vCIf&PH2t+\\[EU",".%(u%3Ol]<DPA[\\{$M@@","g8Q`)(r]rqUz;\\Dw?:4H","lS^_lEeJ~S'n<Flwc^d5","5qQ||JJnl>f{k8:83m)I","4$BaTp9%mKQS$mO.g*Ue","Bs31e,qS2i).6,_J#=|M","w;n=XJI>FoqTQ\\TwYE'V","38LF"])))))))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,⟨r6,r7⟩⟩,⟨r8,⟨r9,r10⟩⟩⟩⟩,⟨⟨⟨r11,r12⟩,⟨r13,⟨r14,aA⟩⟩⟩,⟨⟨r16,⟨cZ,r18⟩⟩,⟨bJ,⟨r20,r21⟩⟩⟩⟩⟩,⟨⟨⟨⟨cS,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩,⟨⟨r27,⟨r28,r29⟩⟩,⟨dI,⟨r31,dp⟩⟩⟩⟩,⟨⟨⟨r33,⟨dK,r35⟩⟩,⟨dJ,⟨dA,dC⟩⟩⟩,⟨⟨bI,⟨r40,r41⟩⟩,⟨dF,⟨r43,r44⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨c_,cU⟩,⟨r47,⟨r48,cV⟩⟩⟩,⟨⟨r50,⟨r51,r52⟩⟩,⟨cW,⟨r54,r55⟩⟩⟩⟩,⟨⟨⟨bF,⟨r57,bK⟩⟩,⟨r59,⟨dk,r61⟩⟩⟩,⟨⟨dM,⟨r63,cT⟩⟩,⟨r65,⟨r66,dB⟩⟩⟩⟩⟩,⟨⟨⟨⟨r68,r69⟩,⟨r70,⟨r71,bG⟩⟩⟩,⟨⟨dL,⟨r74,r75⟩⟩,⟨r76,⟨r77,r78⟩⟩⟩⟩,⟨⟨⟨bH,⟨r80,dj⟩⟩,⟨r82,⟨r83,dD⟩⟩⟩,⟨⟨di,⟨r86,r87⟩⟩,⟨dH,⟨r89,r90⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def am:=tree85 d (fun i=>[aC,b7,cH,b9,cI,cJ,cK,cL,cM,cN,cO,ba,cP,cQ].getD i aC) (fun i=>[(uA),(uP0),(uPm),(uIE),(uAd),(uBQ),((fun t=>jU (t%268435456) (t >>> 28))),(uJU),(uIq),(uAw),(uBA),(uFg),(uAj),(uOC),(uBh),(uP7),(uCG),(uC8),(uQW),(uAt),(uAe),(uE2),(uC6),(uFl),(uV0),(uaE),(uTK),(uQV),(uC9),(uMe),(uWJ),(uCB),(uBx),(uG7),(uL8),(uEg),(uBO),(uBi),(uJ),(uSh),(uDK),(uGE),(uHU),(uF7),(uCP),(uHM),(uB0),(uNl),(uAV),(uSi),(uJi),(uGp),(uZU),(uZM)].getD i (uA)) (uA) 7 4 6
theorem qRH {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32:ℤ}
 (r0:x92 x18 x8)
 (r1:J5r x19 x29 x18)
 (r2:J4V x19 x8 x29 x18)
 (r3:0<=x20)
 (r4:xK9 x20 x29 x8 x6)
 (r5:bZx x20 x29 x8 x6)
 (r6:xce x20 x13)
 (r7:x92 x20 x13)
 (r8:J5U x21 x18)
 (r9:J6i x21 x18 x6 x16)
 (r10:J5H x21 x18 x6 x16)
 (r11:J6L x22 x6)
 (r12:x9g x22 x21)
 (r13:J5I x22 x6 x21)
 (r14:0<=x23+x15+x5)
 (aA:J4x x23 x32 x4 x15 x5)
 (r16:J76 x24 x27 x32)
 (cW:0<=x24+x0+4*x5)
 (r18:J5y x24 x27 x32 x0 x5)
 (bI:J5n x15 x25)
 (r20:J5w x4 x5 x9)
 (r21:J7J x4 x5 x10)
 (bK:xcH x15 x11)
 (r23:xcH x6 x12)
 (r24:xb9 x6 x12)
 (r25:0<=x6)
 (r26:0<=1+x16)
 (r27:xAz x6 x16 x26 x30)
 (r28:xcJ x29 x26 x14)
 (r29:x9j x29 x26 x14)
 (dB:0<=x18)
 (r31:x92 x18 x29)
 (di:J5F x8 x17)
 (r33:xAC x30)
 (dD:0<=x0)
 (r35:0<=1+(-1)*x0)
 (dC:0<=x32)
 (dj:xK7 x26 x7 x0)
 (dp:xcJ x3 x7 x15)
 (bH:x9j x3 x7 x15)
 (r40:x_A x19 x6 x4)
 (r41:xvw x26 x14 x6 x4 x13 x3)
 (dA:x9g x27 x22)
 (r43:x85 x27 x22)
 (r44:xKG x27 x5)
 (cZ:J4p x28 x23)
 (cT:J5T x28 x24)
 (r47:0<=x14)
 (r48:0<=x15)
 (cU:x85 x0 x25)
 (r50:0<=3+x5+x17)
 (r51:J6A x14 x18 x6 x3)
 (r52:0<=x31)
 (cV:x85 x7 x1)
 (r54:0<=x1+x7)
 (r55:J6k x4 x5 x9)
 (bF:0<=(-8)*x10+x2)
 (r57:J7b x1 x7 x14 x32 x15 x31)
 (bJ:x92 x15 x11)
 (r59:JcF x17 x28 x7 x12 x1 x5 x2)
 (c_:bZV x12)
 (r61:bZa x11)
 (dF:Jdx x6 x12 x26)
 (r63:(0<= -1+x4+(-1)*x5+(-1)*x10+(-4)*x9\/0<=(-1)*x4+x5+x10+4*x9))
 (cS:Jbz x4 x5 x10 x9)
 (r65:J53 x13)
 (r66:(0<=3+x11+(-1)*x29+x5+x7+4*x10+x17+x12\/0<= -4+(-1)*x11+x29+(-1)*x5+(-1)*x7+(-4)*x10+(-1)*x17+(-1)*x12))
 (dk:(0<=3+x18+(-1)*x22+x11+(-1)*x29+(-2)*x5+4*x10+x17+x7+x12+x14+x32\/0<= -4+(-1)*x18+x22+(-1)*x11+x29+2*x5+(-4)*x10+(-1)*x17+(-1)*x7+(-1)*x12+(-1)*x14+(-1)*x32))
 (r68:(0<=3+x11+(-1)*x29+4*x10+x17+x7+x12+x5+x14+x32\/0<= -4+(-1)*x11+x29+(-4)*x10+(-1)*x17+(-1)*x7+(-1)*x12+(-1)*x5+(-1)*x14+(-1)*x32))
 (r69:(0<=5+(-2)*x18+(-1)*x8+2*x11+8*x10+2*x17+2*x7+2*x12+2*x14+2*x32+(-1)*x29\/0<= -6+2*x18+x8+(-2)*x11+(-8)*x10+(-2)*x17+(-2)*x7+(-2)*x12+(-2)*x14+(-2)*x32+x29))
 (r70:JeG x18 x8 x0 x7 x12 x3)
 (r71:(0<=x8+x0+x7+4*x10+x12+(-1)*x18\/0<= -1+(-1)*x8+(-1)*x0+(-1)*x7+(-4)*x10+(-1)*x12+x18))
 (bG:(0<=(-1)*x6+(-1)*x4+x5+2*x9+x15+3*x10\/0<= -1+x6+x4+(-1)*x5+(-2)*x9+(-1)*x15+(-3)*x10))
 : False:=by
 exact Gap74.uci (jYi x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32)
  (efAL yEU yyT (l yOi) Jhn (l (q (a (a (a jVS jVw) (v 8)) (v 6)))) (l yOj) yyO (l (q (a jVl Jg6))) (l V10) yOk (l yOl) yOm JS3 (l yOn) yNR (l yOo) (l V12) (l yNS) (l V13) (l yyU) (l (q (a Jj3 JhI))) (l (q (a yLt JZz))) (l (q (a jVM xhL))) (l (q (a (v 6) JfX))) yEV Jle yOp (l (q yOq)) JZF JZG Jh3 yyV yOr JRZ JgS Jh6 Jj8 yFc (l V0M) yEW yOs (l yOt) (l V14) yyW yOu (l yyX) (l yFd) Jl6 Jn1 JQi (l (q (a yXq jVT))) (l yEX) Jip yz3 yz4 (l (q (a Jl9 Jhw))) (l (q (a JZA (v 2)))) (l yOv) (l (q (a jVo xnV))) (l (q (a V15 jVH))) JiD JkZ (l (o (q (a (a yC0 jVN) jVs)) (q (a (a Jl7 jVI) jVV)))) (l (o (q (a (a yxc jVD) JhI)) (q (a (a Jl9 jVB) Jhw)))) (l (o (q (a (a yEl Jar) Jkc)) (q (a (a yEm JfS) JnB)))) JSd (l (o (q (a (a (a (a (a (a (a (k 3) jVG) jVw) (v 5)) (v 7)) Jj5) jVT) jVI)) (q (a (a (a (a (a (a (a Jgx jVJ) jVd) jVE) jVF) Jkj) jVg) jVN)))) (l (o (q (a (a (a (a (a (a (a (a (a (a yMh jVb) jVG) jVw) JgC) Jj5) jVT) (v 7)) jVI) jVK) jV3)) (q (a (a (a (a (a (a (a (a (a (a yMi jVO) jVJ) jVd) JgG) Jkj) jVg) jVF) jVN) jVq) jV5)))) (l (o (q (a (a (a (a (a (a (a (a (a (k 3) jVG) jVw) Jj5) jVT) (v 7)) jVI) (v 5)) jVK) jV3)) (q (a (a (a (a (a (a (a (a (a Jgx jVJ) jVd) Jkj) jVg) jVF) jVN) jVE) jVq) jV5)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (k 5) Jgo) jVA) xnV) JZz) Jgs) Jgm) Jck) Jg9) Jj6) jVw)) (q (a (a (a (a (a (a (a (a (a (a Jh4 Jgq) (v 8)) xhL) JZA) Jgl) Jgb) JfX) Jge) Jk0) jVd)))) (l (o (q (a (a (a (a (a ymk jVA) jVj) jVF) jVN) jVP)) (q (a (a (a (a (a jVn (v 8)) (v 0)) (v 7)) jVI) (v 3))))) (l (o (q (a (a (a (a (a (v 8) (v 0)) (v 7)) Jj5) jVI) jVn)) (q (a (a (a (a (a Jhr jVj) jVF) Jkj) jVN) jVZ)))) (l (o (q (a (a (a (a (a jVQ jVY) (v 5)) jV6) jVM) Jrq)) (q (a (a (a (a (a JjS (v 4)) jVE) xKA) jVo) JSc)))))
  (d 45 (am (n75 ["A}MLC$@|&y02B$9q^","|iOm3_89\\AY=S6yFh","Ru>#s(2v[)<Z4?q*5","ga,|W7IO9.?h{]M"])) (d 60 (uA 0xa24058) (d 10 (d 62 aC (d 64 b7 (d 63 (am (n75 ["28R6~u)qmPrBiC}G`i{","L^\\:Hi~^vA(_jA,h8Zu","5~WZ/[rT<Wkl04nZGe/","Qnpo]`rd/.a|:=+9r==","Y$gm@CD=URnXy/bQ9k&","q@VGf7ue.e9eTygEQr9","l}DPrVWd?ichv$,yU1I","s?RgVsb#5s),VUOa>e[","oF,[3QuM/y+(w8Q"])) (d 46 b9 (d 18 (am (n75 [":]^N'3OCkF8A0*`'fFb~","7uMw@<\\{]lH:xmqL8b5~","c5SX>r?O@\\wOy]ij4D%@","6ysW#kWHk'60gD7VNx=7","I$)1b715$EE2aD`nb/yZ","$eXAI'%2z4lsFg|,2H,[","'%Z,njE5t%2OZ%@U:wmY","e@3S\\G7;a;*9&hmBJUec","_N;wBf[\\)ckNRRV5tQ{{","pCnzzR=}0jY5ML*Ks_|+","[uc;N#.sXXY6PT8FdG,3","%X~U`&'ve@=[B/}k^Qtk","&7{qex_C7#5uBNL^>Pn1","9#~Vq:Pdwtl,;scyP9t\\","6ZQW@iBX+b\\F;c>0Mz%O","YeOTHxn0q'A3y>dIM,0B","Eo%ZKLd6>TQHSUic%&HY","KL~cho2}Vj*AWNN)(~;6","7~'.:MFNFQidN?tjy`gU","S1@(4B^YcKaok@Ik&0FH","<j,e\\>s`BTR;2Ge,3_ZE","Re[~v4\\JQ)oX3*zz)`JC","6N^IlB(H.{y\\Yo=1(hvJ","DFdA{F){1EsvQ]GEN+E{","%~uDC<D]~cdUZe01U7o{","LOE6f/1dn?&+h]2nMZl:","30B3YsBPj7T1`~Si?w5b","D#^]MbGNj[OMv^aB3Ma'",":;h:<_d9`2(Z9gz{3eH/","W8pm^@&~gj.=n?{,}H?O","|$FgUN=j@nEl@c8F*zva",";1s,UP:gtwrJh&2>hv_H","Yb<Ir(6wwX51%Nrj9Q]T","j@f9GDP$T32Plc>)'F5x","kO%Rgt%_`?r&{wRlq%<m","E*[A.M=O>>84she|h}dg","KIgMLg']&x]/Gz8IZ0^3","erA)<Z7CRVz4bh|ioz71","+Zg})G^$2rSoD{Wtra*C","n?|,G3_UeI+\\Xvu6jIuT","h4b<Z)z3i.gMf<_dP@i.",":)v9+AJn_i.L\\KsMDT8s","(\\7%ihVI5`1n_4t{Ex7p","{L%:,lxh_)~h\\CnwOeCL","|@Ku+6Mlc@/3y4>'fD%9","}eeb4_$k7~?l?ftd^jJn","E?\\1}"])) (d 13 ba (d 65 (am (n75 ["'y+_{'s4,XzZ]U{dmmV*","xVBQx&\\1%e1BDL%,Oa?D","bBbL+?KYu{:vU+|y`BC5","Zt5Fs,11c@JwB2E`UF`x","=jlD&dnypd+%JS._XPLQ","7{#.x#:e%,='cK,YpB&@",";B3n0rG;J&Tu&xR6}pUk","f1DscA>lV+O@?\\[E*4kz","0^fKr2{>A|L6bPm{Pn[]","F_Cl#w16K`f8fmkx{L$Z","%p+ik*R^TA>SP2/_TASF","FK`9YZgw{`16QN+=3^<.","&7hm#fBk}k/;ui`1XZ7S","M8~35rQW)qr;(z(.*_|Z","A#_Bo=XgpM361z..fH1R","5ThZS]@A^c(ND>d%JOQ`","YK}}R8M~t'o;2s;w$0=D","bP{2{;m$lxo%qtUg/#4R","$cwVYrG5_^mF)J3pZ**e","jg`qJB4f*E*.b}l<~zB+","s~5#u(RGt>_Edh_.eYU&",">.Ohs0J#fe%ty&'QS]gq","Gq]^^nu:?}jp(zPgkeE^","n5(,>TO1bB(F2l<ML4jG","VCvV>Y%$5|=IEw4:KOM_","?{}3GAF*40eutL0pC%j@","Q(2kE6JUS:;X&9:JYd9`","Yz.&v/~>s:m*5>i.3,Zi","~0|j2*WSxeMZ8rJ|`<]7","s)|4gL1:"])) (am (n75 ["$1K2<8uWW*BM'A^B=?#M","mhq^p,0'%0v`8wrAAD>6","`t>lXs``PRZ~h5l(@hM?","wD'eGQ`e03)wt={GWqbj","aIuHImh18{k^+;\\@4Z?U","D2Z9NW`V|@z47<)?xR(8","[:o_T,PwELw<c7sGA)GF","@#=|.{2`)R%LCchV\\>f^","y+D,xr)MhIZ:msQ:@To9","8=;py5c<*.|AhF9|C`))","z@;QMFyXQlX{3;QK(+}d","Qe};AN)#Q$EOT&=Py4<G","/|X|6%D=f>hvFW/4;/rF","#AZ0~M%w1'k+oJ<lhdtP","Azs9QoK.sM@<)K4'u,?(","njMq\\{z'9(Ux4/j*W>pB",">U`^T%rBbLx+,IH[MykZ","H.AM6%5g<(=d5)jqx:we","|~F^j['X]Bkj2.v6JS$1","bmpTu,STHAM~x}fwX9,C","q$H+=c{7&kUmI2<N348&",".=)5DR^>n+`W{piy\\5Ki","I>QB#2apH\\oHB&,?qk$)","?<$2KSxJex7Kj=m(?^K3","Ht]%{F{w,[Kw[uJJS{6[","V[3qJh_Ct$eN7CT]~vXp","MhdrK,4?t>j@6=p9h2V)",",]y0nTHZ2)pe=BqUNn?D","&/?T3na_<4e{HQ'l:CyR","~v#\\UdgtUG*EmyNB?cxe","gBSdU:2/:&`?>9hYa:df",";_:A,:GQEAtLcu>FIgo0","ids~I.br>_wdBb|=w(>u",".;U}xkz0)TKM$=HK{Q_~","|9SN5S^7rX?u~uxYP?\\n","\\nSfq#+9=[n\\&79To$4Q","o,8C*>vy#U*+J#25Q{M5","}M9DBbC?Dh&"]))))))))) (am (n75 ["/ep5(^mRt8I2H0C<T3n}","Cx6KDj=bJr4MDr,FA=cl",".2_=C|/)}|oi\\vTLnqE9","Ec9h_/k:#*D&4q`xr$\\=","$;8q%T)2+T*SD6p#V,[d","]pBBm$P?yODoW>|5Vu#<","<=VCj<YzAbx628iK'?g3","Wt*|Q_QQ@8.0n[;G|X;M","mplb+uDVQ1wve,wGmK#.","SA~}d=`?A9jyf#+{X9B?","g8J2KO=g::qw)N<#cpc<","goL7dJs{V5u~s.RD|s`w","xgqD*6nFj{di+(["])))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,r12⟩⟩,⟨⟨r13,r14⟩,⟨aA,⟨r16,cW⟩⟩⟩⟩⟩,⟨⟨⟨⟨r18,bI⟩,⟨r20,r21⟩⟩,⟨⟨bK,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩⟩,⟨⟨⟨r27,r28⟩,⟨r29,dB⟩⟩,⟨⟨r31,di⟩,⟨r33,⟨dD,r35⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨dC,dj⟩,⟨dp,bH⟩⟩,⟨⟨r40,r41⟩,⟨dA,⟨r43,r44⟩⟩⟩⟩,⟨⟨⟨cZ,cT⟩,⟨r47,r48⟩⟩,⟨⟨cU,r50⟩,⟨r51,⟨r52,cV⟩⟩⟩⟩⟩,⟨⟨⟨⟨r54,r55⟩,⟨bF,r57⟩⟩,⟨⟨bJ,r59⟩,⟨c_,⟨r61,dF⟩⟩⟩⟩,⟨⟨⟨r63,cS⟩,⟨r65,⟨r66,dk⟩⟩⟩,⟨⟨r68,r69⟩,⟨r70,⟨r71,bG⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem Kev {zF zH zP zPay zQ zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zm zo zpi zs zth zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:J77 za zh zo zy)
 (r8:J5k zth zo zg)
 (r9:(zm>=0))
 (r10:J7a zm zth)
 (r11:J7l zm zi zk)
 (r13:(zy>=0))
 (r14:(zy<=1))
 (dA:(zF>=0))
 (r16:(zF<=1))
 (dF:(zzd>=0))
 (r18:J79 zo zd zF)
 (dj:J5k zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))
 (r21:J8N zm zth zi za zR)
 (dC:J6Z zo zg za zR zth zm zQ)
 (r23:J7s zpi za zi zm ze zh)
 (r24:J5L zpi zT)
 (r25:((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\((4*zs)<=(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))))
 (r28:(zg>=0))
 (r29:(zg1>=0))
 (dk:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))
 (dI:J93 zT zk zi)
 (r41:((zg>0)->(((zm+zi)-ze)<=(za+(2*zQ)))))
 (dJ:(zyy>=0))
 (r44:J8e zX zk zH za zR)
 (dD:J7q zU zo zg zT za zR)
 (r47:J7K zZz zo zg zyy za zR)
 (r48:J7Y zX zY)
 (dp:J7h zU zZz zY)
 (r55:(zd<=zP))
 (dB:((zP+zd)>=0))
 (dL:JaW zg zi zR zth zm zh zP)
 (r61:(((zR-zT)%4)=0))
 (dK:(((zR-zT)-((zR-zT)%8))<=zPay))
 (r80:JaT zP zd zg zzd zg1 zyy)
 (r82:((zg1%2)=0))
 :0<=(((((((((0+(2*zk))+((-1)*zs))+(1*za))+(1*zd))+((-1)*(za%2)))+(7*zi))+(1*zP))+(2*zT))+(1*zPay)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let aA:ℤ:=((1+zm)/2)
  let cU:ℤ:=(min (aA) (zth-zm))
  let bG:ℤ:=(max (0) (zth-aA-za))
  let cW:ℤ:=((1+bG)/2)
  let bH:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let c_:ℤ:=(max (za+3*0) (bH))
  let cV:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let cZ:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let bF:ℤ:=(max (0) (zth-aA-zh-0))
  let cT:ℤ:=((1+bF)/2)
  let bK:ℤ:=((zR-zT)/4)
  let cS:ℤ:=((zR-zT)/8)
  let bJ:ℤ:=((zg1)/2)
  let bI:ℤ:=((za)/2)
  refine qRD (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=zU) (x7:=zX) (x8:=zY) (x9:=zZz) (x10:=za) (x11:=zd) (x12:=aA) (x13:=cT) (x14:=bK) (x15:=cS) (x16:=bJ) (x17:=bI) (x18:=cW) (x19:=zg) (x20:=zg1) (x21:=zh) (x22:=zk) (x23:=zm) (x24:=cU) (x25:=bF) (x26:=bG) (x27:=bH) (x28:=c_) (x29:=cV) (x30:=cZ) (x31:=zo) (x32:=zpi) (x33:=zs) (x34:=zth) (x35:=zy) (x36:=zyy) (x37:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r11;omega) (by clear*-r13;omega) (by clear*-r14;omega) (by clear*-dA;omega) (by clear*-r16;omega) (by clear*-dF;omega) (by clear*-r18;omega) (by clear*-r18;omega) (by clear*-dj;omega) (by clear*-dj;omega) (by clear*-r20;omega) (by clear*-r21;omega) (by clear*-dC;omega) (by clear*-r23;omega) (by clear*-r23;omega) (by clear*-r24;omega) (by clear*-r25;omega) (by clear*-r25;omega) (by clear*-r28;omega) (by clear*-r29;omega) (by clear*-dI;omega) (by clear*-r41;omega) (by clear*-dJ;omega) (by clear*-r44;omega) (by clear*-r44;omega) (by clear*-dD;omega) (by clear*-r47;omega) (by clear*-r47;omega) (by clear*-r48;omega) (by clear*-dp;omega) (by clear*-r55;omega) (by clear*-dB;omega) (by clear*-dL;omega) (by clear*-r61;omega) (by clear*-dK;omega) (by clear*-r80;omega) (by clear*-r80;omega) (by clear*-r80;omega) (by clear*-r82;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let aA:ℤ:=((1+zm)/2)
  let cU:ℤ:=(min (aA) (zth-zm))
  let bG:ℤ:=(max (0) (zth-aA-za))
  let cW:ℤ:=((1+bG)/2)
  let bH:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let c_:ℤ:=(max (za+3*0) (bH))
  let cV:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let cZ:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let dH:ℤ:=(if 0<zg then 1 else 0)
  let di:ℤ:=(if 0<zg1 then 1 else 0)
  let bF:ℤ:=(max (0) (zth-aA-zh-0))
  let cT:ℤ:=((1+bF)/2)
  let bK:ℤ:=((zR-zT)/4)
  let cS:ℤ:=((zR-zT)/8)
  let bJ:ℤ:=((zg1)/2)
  let bI:ℤ:=((za)/2)
  refine qRE (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=zU) (x7:=zX) (x8:=zY) (x9:=zZz) (x10:=za) (x11:=zd) (x12:=aA) (x13:=cT) (x14:=bK) (x15:=cS) (x16:=bJ) (x17:=bI) (x18:=cW) (x19:=zg) (x20:=zg1) (x21:=zh) (x22:=zk) (x23:=zm) (x24:=cU) (x25:=bF) (x26:=bG) (x27:=bH) (x28:=c_) (x29:=cV) (x30:=cZ) (x31:=dH) (x32:=di) (x33:=zo) (x34:=zpi) (x35:=zs) (x36:=zth) (x37:=zy) (x38:=zyy) (x39:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r11;omega) (by clear*-r13;omega) (by clear*-r14;omega) (by clear*-dA;omega) (by clear*-r16;omega) (by clear*-dF;omega) (by clear*-r18;omega) (by clear*-r18;omega) (by clear*-dj;omega) (by clear*-dj;omega) (by clear*-r20;omega) (by clear*-r21;omega) (by clear*-dC;omega) (by clear*-r23;omega) (by clear*-r24;omega) (by clear*-r25;omega) (by clear*-r25;omega) (by clear*-r28;omega) (by clear*-r29;omega) (by clear*-dk;omega) (by clear*-dk;omega) (by clear*-dk;omega) (by clear*-dk;omega) (by clear*-dI;omega) (by clear*-r41;omega) (by clear*-dJ;omega) (by clear*-r44;omega) (by clear*-r44;omega) (by clear*-dD;omega) (by clear*-dD;omega) (by clear*-r47;omega) (by clear*-r48;omega) (by clear*-r48;omega) (by clear*-dp;omega) (by clear*-dp;omega) (by clear*-r55;omega) (by clear*-dB;omega) (by clear*-dL;omega) (by clear*-r61;omega) (by clear*-dK;omega) (by clear*-r80;omega) (by clear*-r80;omega) (by clear*-r82;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let aA:ℤ:=((1+zm)/2)
  let cU:ℤ:=(min (aA) (zth-zm))
  let bG:ℤ:=(max (0) (zth-aA-za))
  let cW:ℤ:=((1+bG)/2)
  let bH:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let c_:ℤ:=(max (za+3*0) (bH))
  let cV:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let cZ:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let di:ℤ:=(if 0<zg1 then 1 else 0)
  let bF:ℤ:=(max (0) (zth-aA-zh-0))
  let cT:ℤ:=((1+bF)/2)
  let bK:ℤ:=((zR-zT)/4)
  let cS:ℤ:=((zR-zT)/8)
  let bJ:ℤ:=((zg1)/2)
  let bI:ℤ:=((za)/2)
  refine qRF (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=zU) (x7:=zX) (x8:=zY) (x9:=zZz) (x10:=za) (x11:=zd) (x12:=aA) (x13:=cT) (x14:=bK) (x15:=cS) (x16:=bJ) (x17:=bI) (x18:=cW) (x19:=zg) (x20:=zg1) (x21:=zh) (x22:=zk) (x23:=zm) (x24:=cU) (x25:=bF) (x26:=bG) (x27:=bH) (x28:=c_) (x29:=cV) (x30:=cZ) (x31:=di) (x32:=zo) (x33:=zpi) (x34:=zs) (x35:=zth) (x36:=zy) (x37:=zyy) (x38:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r11;omega) (by clear*-r13;omega) (by clear*-r14;omega) (by clear*-dA;omega) (by clear*-r16;omega) (by clear*-dF;omega) (by clear*-r18;omega) (by clear*-r18;omega) (by clear*-dj;omega) (by clear*-dj;omega) (by clear*-r21;omega) (by clear*-dC;omega) (by clear*-r23;omega) (by clear*-r23;omega) (by clear*-r24;omega) (by clear*-r25;omega) (by clear*-r25;omega) (by clear*-r28;omega) (by clear*-r29;omega) (by clear*-dk;omega) (by clear*-dI;omega) (by clear*-r41;omega) (by clear*-dJ;omega) (by clear*-r44;omega) (by clear*-r44;omega) (by clear*-dD;omega) (by clear*-dD;omega) (by clear*-r47;omega) (by clear*-r47;omega) (by clear*-r48;omega) (by clear*-r48;omega) (by clear*-r48;omega) (by clear*-dp;omega) (by clear*-dp;omega) (by clear*-dp;omega) (by clear*-r55;omega) (by clear*-dB;omega) (by clear*-dL;omega) (by clear*-r61;omega) (by clear*-dK;omega) (by clear*-r80;omega) (by clear*-r80;omega) (by clear*-r80;omega) (by clear*-r82;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let aA:ℤ:=((1+zm)/2)
  let cU:ℤ:=(min (aA) (zth-zm))
  let bG:ℤ:=(max (0) (zth-aA-za))
  let cW:ℤ:=((1+bG)/2)
  let bH:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let c_:ℤ:=(max (za+3*1) (bH))
  let cV:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let cZ:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let dH:ℤ:=(if 0<zg then 1 else 0)
  let di:ℤ:=(if 0<zg1 then 1 else 0)
  let bF:ℤ:=(max (0) (zth-aA-zh-1))
  let cT:ℤ:=((1+bF)/2)
  let bK:ℤ:=((zR-zT)/4)
  let cS:ℤ:=((zR-zT)/8)
  let bJ:ℤ:=((zg1)/2)
  let bI:ℤ:=((za)/2)
  refine qRG (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=aA) (x9:=cT) (x10:=bK) (x11:=cS) (x12:=bJ) (x13:=bI) (x14:=cW) (x15:=zg) (x16:=zg1) (x17:=zh) (x18:=zk) (x19:=zm) (x20:=cU) (x21:=bF) (x22:=bG) (x23:=bH) (x24:=c_) (x25:=cV) (x26:=cZ) (x27:=dH) (x28:=di) (x29:=zo) (x30:=zpi) (x31:=zs) (x32:=zth) (x33:=zy) (x34:=zyy) (x35:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r11;omega) (by clear*-r13;omega) (by clear*-r14;omega) (by clear*-dA;omega) (by clear*-r16;omega) (by clear*-dF;omega) (by clear*-r18;omega) (by clear*-r18;omega) (by clear*-dj;omega) (by clear*-dj;omega) (by clear*-r21;omega) (by clear*-dC;omega) (by clear*-r23;omega) (by clear*-r23;omega) (by clear*-r24;omega) (by clear*-r25;omega) (by clear*-r25;omega) (by clear*-r28;omega) (by clear*-r29;omega) (by clear*-dk;omega) (by clear*-dk;omega) (by clear*-dI;omega) (by clear*-r41;omega) (by clear*-dJ;omega) (by clear*-r55;omega) (by clear*-dB;omega) (by clear*-dL;omega) (by clear*-r61;omega) (by clear*-dK;omega) (by clear*-r80;omega) (by clear*-r82;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let aA:ℤ:=((1+zm)/2)
  let cU:ℤ:=(min (aA) (zth-zm))
  let bG:ℤ:=(max (0) (zth-aA-za))
  let cW:ℤ:=((1+bG)/2)
  let bH:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let c_:ℤ:=(max (za+3*1) (bH))
  let cV:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let cZ:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let di:ℤ:=(if 0<zg1 then 1 else 0)
  let bK:ℤ:=((zR-zT)/4)
  let cS:ℤ:=((zR-zT)/8)
  let bJ:ℤ:=((zg1)/2)
  let bI:ℤ:=((za)/2)
  refine qRH (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=aA) (x9:=bK) (x10:=cS) (x11:=bJ) (x12:=bI) (x13:=cW) (x14:=zg) (x15:=zg1) (x16:=zh) (x17:=zk) (x18:=zm) (x19:=cU) (x20:=bG) (x21:=bH) (x22:=c_) (x23:=cV) (x24:=cZ) (x25:=di) (x26:=zo) (x27:=zpi) (x28:=zs) (x29:=zth) (x30:=zy) (x31:=zyy) (x32:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r11;omega) (by clear*-r14;omega) (by clear*-dA;omega) (by clear*-r16;omega) (by clear*-dF;omega) (by clear*-r18;omega) (by clear*-dj;omega) (by clear*-dj;omega) (by clear*-r21;omega) (by clear*-dC;omega) (by clear*-r23;omega) (by clear*-r23;omega) (by clear*-r24;omega) (by clear*-r25;omega) (by clear*-r25;omega) (by clear*-r28;omega) (by clear*-r29;omega) (by clear*-dk;omega) (by clear*-dI;omega) (by clear*-r41;omega) (by clear*-dJ;omega) (by clear*-r55;omega) (by clear*-dB;omega) (by clear*-r61;omega) (by clear*-dK;omega) (by clear*-r80;omega) (by clear*-r82;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
end ProximityPrize.SubmissionBinaryLower.uhf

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
private abbrev JA:=uSL 0x444e01316c004f3312
private abbrev JB:=jU 9542291 0x1ff144130778a01d8e54b9f06c0d0212103284b92
private abbrev JC:=jU 6326919 0x1fb600382927
private abbrev JD:=uAS 0x7fd218e2018c847f193424fcc8f2e1cb1a2628cca370e8cb2
private abbrev JE:=d 7 (uGG 0x1fe144f08099e409e65a24c26f01368a5965c96ae084da) JD
private abbrev JF:=uG1 0x27505fc03010c19124120b082810912a004c14392
private abbrev JG:=uQS 0x9e809c7f00781089a009c49404e1621411248b8250ca
private abbrev JH:=d 66 JF JG
private abbrev JI:=uA 0xb64047
private abbrev JJ:=uAS 0x1ba6ffa4a018c84cc9a127e647970e58d13123f0cca370e8cb2
private abbrev JK:=d 66 JJ (uCI 0x18e79fc7fd2500c51f8847f193424fcc8f2e1cb1a2628cca370e8cb2)
private abbrev JL:=uHd 0x1d79a7641301d4d67a5c44e52a4bb2
private abbrev JM:=uAI 0x864c3c2132
private abbrev JN:=jU 4264594 0xf2fa4a5131e9be6198450085c0f8ea
private abbrev JO:=uAS 0x7fd218e2018c887e993424fcc8f2e1cb1a2628cca370e8cb2
private abbrev JP:=uDk 0x1d7939098ee4240464c5ea38a12
private abbrev JQ:=jU 10654362 0x13fc1929189878d1c6c6c4c8cec043c2464606041e102222013132b0b43
private abbrev JR:=jU 7377421 0x59ff79a1b1721baf0112
private abbrev JS:=uGG 0x1fe144f08099e489d65a24c26f01368a5965c96ae084da
private abbrev JT:=uA 0xae404c
private abbrev JU:=uFW 0x1389e2098f56749c4c0f000200845f
private abbrev JV:=uCn 0x1fe08f1123c44a326849c971254293265c44835681099a
private abbrev JW:=uM 0x13e0c72
private abbrev JX:=d 50 JW (uG 0x8827c0c8472)
private abbrev JY:=uM 0x13e0e71
private abbrev JZ:=jU 7377422 0x525ff79a1b1721ba72112
private abbrev Ja:=uG 0x4681a208472
private abbrev Jb:=d 50 (uM 0x11a1e72) Ja
private abbrev Jc:=uM 0x11a2071
private abbrev Jd:=uG 0x103501708252
private abbrev Je:=uG 0x1014514c8472
private abbrev Jf:=uAI 0x51903c2132
private abbrev Jg:=uHq 0x31879e4dfe2607c1324a062e6023444116942ec198489a361a26a
private abbrev Jh:=uBm 0x9debe92944cf5be61984530f481efa53ea
private abbrev Ji:=d 36 (jU 9540243 0x1ff3907c4fce04f3aeb87f0c6c87b0cb1075b05a) JB
private abbrev Jj:=jU 8491538 0xff82631c8063426cb44bf04be28994c84f3672
private abbrev Jk:=uEu 0x13b039390262d884e27238a92
private abbrev Jl:=uCT 0x278c8a4f96279bb4d8136085945344fa3e3a45a
private abbrev Jm:=uJh 0x1fe9390c2d8012110d340611d38434e08fc4
private abbrev Jn:=d 17 JD (uAX 0x1fe231c80c684ce24a062e6023444116945d9244e361a26a)
private abbrev Jo:=jU 5280395 0x889c02621c4c447331
private abbrev Jp:=jU 6361739 0x128c4f104e56c091e5e2
private abbrev Jq:=uA 0xb14046
private abbrev Jr:=uR 0x805441422b20413421
private abbrev Js:=uE 0xa844404053
private abbrev Jt:=uAI 0x82543a212f
private abbrev Ju:=jU 9540110 0x2965ff7bb24a06d930817eada201
private abbrev Jv:=uC4 0x13d00fe6280860c8920905840408489400260bb91
private abbrev Jw:=uS 0x9c274c07f61702113401389281385881044924c12ec9
private abbrev Jx:=d 45 (uJ 0x7f617020f02224a04e162041124930202ec9) (d 66 Jv Jw)
private abbrev Jy:=uDl 0x7beac7a5133d6f9862114022607fe9
private abbrev Jz:=uA 0xb0404a
private abbrev J0:=jU 5282444 0x7909c009443d023a4ce1
private abbrev J1:=d 65 (d 45 (uIY 0x9e38f902611f39080118f139b8a11) (uNq 0x9c3df8f90251c11f39080118f139b8a11)) (d 68 (d 44 (uIY 0x9e38f902621ef9080118f139b8a11) Jt) (uDk 0x1eb8f9098ee4200463c5e9b8a11))
private abbrev J2:=uB7 0x1610226a89a21
private abbrev J3:=d 65 (d 45 (uM 0x112286d) (uG 0x4480240846d)) (d 44 (uM 0x1122a6c) Jt)
private abbrev J4:=uQT 0x270dfcb918e939333892818b9808c110450789b24899b61a241
private abbrev J5:=uQT 0x270dfcb918e939733492818b9808c110450789b24899b61a241
private abbrev J6:=uG 0x8491968824f
private abbrev J7:=d 85 (uG 0x8d2940c846d) J6
private abbrev J8:=uG 0x10242958846d
private abbrev J9:=uAI 0x4a953a212f
private abbrev JAA:=d 44 (uM 0x14a0e6c) J6
private abbrev JAB:=d 44 (uM 0x420b46c) J9
private abbrev JAC:=jU 6331025 0x5ad09e204dc8390ea21e080201097
private abbrev JAD:=jU 2101899 0x2bc08be04022532
private abbrev JAE:=d 54 (uM 0x4189a76) (uG 0x85831288476)
private abbrev JAF:=uM 0x4189c75
private abbrev JAG:=d 81 JAE (d 53 JAF (uBH 0x20344afd132))
private abbrev JAH:=uGL 0xff8b2bf4122b03bb598c86414e8d83a540a0b408125309dc8d0ed2
private abbrev JAI:=uA 0xbc404c
private abbrev JAJ:=uAo 0xfffda2e560ef2c98d0d049f4c0753838b4e09a11dd19ba3a8aa516a
private abbrev JAK:=uFi 0x124f7d9bfa6404e24eaa9130ba1302f514c30b92276968e8a4e2
private abbrev JAL:=uM 0x11a0c76
private abbrev JAM:=uM 0x11a0e75
private abbrev JAN:=uM 0x404b67b
private abbrev JAO:=uG 0x829197c8452
private abbrev JAP:=d 92 (uG 0x972340c8476) JAO
private abbrev JAQ:=uAI 0x55953f2232
private abbrev JAR:=d 97 (d 54 (uM 0x4509a76) (uG 0x878a1288476)) JAQ
private abbrev JAS:=uC4 0x3f929f0f81101008832840314f284a1e087ec1914
private abbrev JAT:=uCs 0x89a44120a23146212442a3e0ad22
private abbrev JAU:=d 73 (uKf 0x565b8882518e124a5e893f84a22) (d 77 (d 79 JAS JAJ) JAT)
private abbrev JAV:=uCI 0x1fe98af9360ef4811e68d0994277013e1482974c1762774c89e391290ea
private abbrev JAW:=uK9 0x3fe325fc7f7941da7e527f14503973015c2a0ab8917a1e48ba361a272
private abbrev JAX:=uAX 0x97f3fbca0eea8fd28a072e602b854157125e8f245e361a272
private abbrev JAY:=uE 0x9140424963
private abbrev JAZ:=d 67 JAY (uKt 0xdfc9e31f749cd0450009d743)
private abbrev aq:=uVO 0xdf82788fb4e910004fa40a1
private abbrev al:=uVO 0xdf82788fb4c950004fa40a1
private abbrev aC:=uA 0xb8404a
private abbrev aD:=jU 6326919 0x1ff60038231f
private abbrev aF:=uM 0x400ba70
private abbrev aG:=uA 0xbf4046
private abbrev aH:=uAP 0x378dff4bf94277cc9922fe647870e58d2123f0cc9770e8cb1
private abbrev aI:=uJV 0x4e879c8f07c588200080131cbe1
private abbrev aJ:=uaL 0x9159c3fe296c8560accb404f9a386194507910324bd1
private abbrev aK:=uJV 0x4e879c8f47a588200080131cbe1
private abbrev aL:=uBO 0x28a42f2245551c1010145150291111
private abbrev aM:=jU 3181074 0x247af35d62e5c0700501c48c5b
private abbrev aN:=uDk 0x1d75e3efe9ef17908011a13978a11
private abbrev aO:=uFA 0xffada3eefee8bef8c8ca4bf4c0743838b4e1209dc19b97a8aa5169
private abbrev aP:=uCF 0x4e7e07f4258103c0792501385881044921e00984dc9
private abbrev aQ:=d 43 (uM 0x404c26b) (uG 0x10122264846b)
private abbrev aR:=uM 0x404c46a
private abbrev aS:=uCw 0x2e3dd3dfe8f5db5d5e0404000a6b669e29
private abbrev aT:=jU 3185292 0xea05fdcf28006313c06
private abbrev aU:=uBe 0x20131890
private abbrev aV:=d 43 (uL 0x35eb) (uBK 0x67b1e2fdfe13fca274ce338925a8b9808c11045a50f649135d864e9)
private abbrev aW:=uG 0x8c92164824e
private abbrev aX:=uJj 0x67b1e5bfc26fca274ce338925a8b9808c11045a507b24899761a269
private abbrev aY:=uAD 0x7f84ff231d274cce2496a2e6023044116943d9244d761a269
private abbrev aZ:=uJj 0x67c6ff09bf231d274ce338925a8b9808c11045a507b24899761a269
private abbrev a_:=uAD 0x7f84ff231d275ccd2496a2e6023044116943d9244d761a269
private abbrev b7:=uG 0x8597164824e
private abbrev aj:=uA 0xa24052
private abbrev av:=uA 0xb04047
private abbrev b9:=uBJ 0x271e2cee40ed13c6340d67d18f425c5dfa
private abbrev ba:=uIZ 0x329744e0098278d0759f49a12ebb
private abbrev be:=uZO 0x4d116ee83a593071ef4c744b177c5
private abbrev am:=uE 0x9140424966
private abbrev ao:=uKt 0xdfc9e31f749cf0470009d745
private abbrev bf:=d 70 am ao
private abbrev bj:=jU 7408269 0xc487a7d84f6a2061c004385
private abbrev JBA:=jU 5280268 0x8f89c026139a33abafa
private abbrev JBB:=jU 5278223 0x11e4e04943c78247789004dd
private abbrev JBC:=jU 6326924 0x103a7a1316b60910ea885
private abbrev JBD:=uVO 0xdf82788fb4e9500051a40a2
private abbrev JBE:=uGW 0x42588e0cb2a848212044810484d592
private abbrev JBF:=uVO 0xdf82788fb4c9900051a40a2
private abbrev JBG:=jU 7408143 0x3f9f354713c61e4b4749b0491d705
private abbrev JBH:=jU 6326919 0x1ffa00382721
private abbrev JBI:=jU 5276171 0x20be09c47b1a6048ac2
private abbrev JBJ:=d 46 (uL 0x2eee) (uI 0x815a426e)
private abbrev JBK:=uL 0x2f6d
private abbrev JBL:=d 78 JBJ (d 45 JBK (d 79 (jU 9540246 0x7fc1deaa609b407675487670fe18d80f411220c260076876cca) (uCG 0x1fcf4262cf91940727a0f1227f8d0e3224b02124cc1d82457b2)))
private abbrev JBM:=d 80 (d 11 (uHC 0x9f5ff0f2821262662642922e122a0a2626820270660004732) (uGN 0x97affb0b3d506173199c4e424a8c02a2c060a052411200ae0e211080580282)) (jU 5282323 0x4e4f7f67a8e4743e2c41100400a0ebe2)
private abbrev JBN:=d 79 (jU 8522259 0x1fe1dbd5f116c327831cc4344d00c4244e0f855c05) (d 11 (uAo 0xff8e6cfa4c20c678478c8c9cbf4c474bc3cb4245c9ac1dc1999000236a) (uDX (n75 [",(<,6YDO^PJe.'","k+5HeQ?jONPy*q","&j*.CV8#+']:nC"])))
private abbrev JBO:=jU 7412238 0x3fd70ba1fbd1486d42156cb2402
private abbrev JBP:=uAP 0x375dfe7cbf94277cc9922fe647970e58d0f123f0cc9770e8cb2
private abbrev JBQ:=d 79 (uTB 0x770ff8f59c3ea905c3566c2316030ea55e1c9882) (uFA 0xff8eecdaae8bef8c8ca4bf4c074b838b4e07a09dc19b97a8aa516a)
private abbrev JBR:=uKt 0xdfc9e31f747d10470009d745
private abbrev JBS:=jU 10656411 0x13fe1da830990cce1b0d84c463b34880122402018c0060308c261313a0482403
private abbrev JBT:=jU 8456724 0x7f86efdf4507b2436c7ccd4b034430030098c36dd
private abbrev JBU:=uG 0x859116c824f
private abbrev JBV:=uAj 0x13cf1ebecd4a1f7a94900b611484c1f974282a
private abbrev JBW:=d 46 (uM 0x1860c6e) (uG 0x8230c0c846e)
private abbrev JBX:=uM 0x1860e6d
private abbrev JBY:=uaO 0x1470fd2bfedc8fd02362c8a2180908866347e48012
private abbrev JBZ:=uHe 0x2ba7f051efaaa5200b304290684ca197d2
private abbrev bl:=uUv 0xe54be3fb4e4790c184010392f
private abbrev ap:=uG 0x11920290846e
private abbrev ak:=uG 0x1165616c824f
private abbrev bm:=uEu 0x16f8bc84dd83e66263603b31a
private theorem bk {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false)->False) (r:known c (follow g i true)->False) (h:known c g):False:=
 (choose h i).elim l r
private def a8:=tree85 d (fun i=>[JA,JB,JC,JE,JH,JF,JI,JK,JL,JM,JN,JO,JP,JQ,JR,JS,JT,JU,JV,JX,JY,JZ,Jb,Jc,Jd,JW,Je,Jf,Jg,Jh,Ji,Jj,Jk,Jl,Jm,JJ,JG,Ja,Jn].getD i JA) (fun i=>[(uFK),(uA),(uKt),((fun t=>jU (t%268435456) (t >>> 28))),(uEz),(uE4),(uGH),(uNq),(uCn),(uCD),(uAN),(uAm),(uJa),(uQn),(uCF),(uOY),(uAv),(uHw),(uTR),(uBH),(uHd),(uPy),(uSM),(s 4 6 18),(uCI),(uCP),(uG1),(uCT),(uFj),(uEi),(uPx),(uGt),(uG),(uE0),(uHy),(uOV),(uA4),(uAI),(uIw),(uOb),(uFi),(uAS),(uWL),(uD3),(uAo),(uMG),(uSN),(uJh),(uAV),(uWe),(uEr),(uI4),(uCJ),(uSQ),(uHg),(uGJ),(uPw),(uIY),(uYe),(uMu),(uM),(uAG),(uGN),(uCA),(uA3),(uMj),(uHq),(uLH),(uK9),(uBA),(uYJ),(uCi),(uWd),(uJt),(uB4),(uaq),(uS),(uAX),(uBQ),(uAj)].getD i (uFK)) (uFK) 7 6 7
theorem qPN {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:ℤ}
 (r0:0<=x22)
 (r1:J4C x22 x21 x28)
 (r2:x_z x22 x21 x28)
 (r3:xce x21 x10)
 (r4:x92 x21 x10)
 (r5:0<=x23)
 (r6:xK9 x23 x28 x10 x8)
 (r7:bZx x23 x28 x10 x8)
 (r8:xce x23 x12)
 (r9:x92 x23 x12)
 (r10:0<=x24)
 (r11:xK9 x24 x28 x10 x19)
 (r12:bZx x24 x28 x10 x19)
 (r13:xce x24 x13)
 (r14:x92 x24 x13)
 (aw:x85 x25 x17)
 (r16:x85 x25 x18)
 (bE:xgy x25 x17 x18)
 (r18:xcJ x18 x31 x14)
 (bt:Jd5 x3 x4 x15)
 (r20:J8X x18 x16)
 (r21:xb9 x8 x11)
 (bx:0<=x8)
 (r23:0<=x19)
 (r24:J4n x8 x19 x26 x29)
 (r25:xAz x8 x19 x26 x29)
 (r26:xcJ x28 x26 x17)
 (r27:x9j x28 x26 x17)
 (r28:x92 x21 x28)
 (r29:x85 x20 x22)
 (bP:xAC x29)
 (r31:0<=x0)
 (bJ:xvq x26 x9 x0)
 (r33:xK7 x26 x9 x0)
 (bS:x9j x2 x9 x18)
 (r35:J5G x28 x21 x10 x8 x3)
 (bQ:Jb1 x28 x21 x10 x8 x3)
 (bK:xvw x26 x17 x8 x3 x12 x2)
 (bM:0<=x17)
 (bq:0<=x18)
 (r40:J6A x17 x21 x8 x2)
 (r41:0<=x30)
 (bO:x_v x6 x26 x17 x20 x8 x3)
 (r43:x_u x6 x26 x17 x20 x8 x3)
 (r44:xKI x5 x26 x17 x4 x8 x3)
 (bF:x_y x5 x26 x17 x4 x8 x3)
 (bB:xKF x7 x26 x17 x30 x8 x3)
 (r47:xgy x5 x7 x6)
 (r48:xgy x6 x5 x7)
 (bC:J9Y x18 x31)
 (r50:xAB x18 x31)
 (r51:J8L x17 x3 x13 x1)
 (r52:J7f x9 x25 x1)
 (bD:x9j x18 x31 x14)
 (r54:0<=(-1)*x3+x4+32*x15)
 (r55:J8M x16 x27)
 (aA:0<= -1+x20+x9+(-1)*x26+(-2)*x11+(-1)*x1+(-5)*x27)
 (r57:bZV x16)
 (bu:bZV x11)
 (r59:bZa x10)
 (bI:bZa x13)
 (r61:bZa x15)
 (bU:J55 x14)
 (r63:bZa x12)
 (bA:J9u x10)
 (r65:(0<=45+(-1)*x19\/0<= -46+x19))
 (r66:xnU x16)
 (bL:JaH x2)
 (r68:J6u x1)
 (r69:x_x x16)
 (r70:(0<= -24+(-1)*x29\/0<=23+x29))
 (r71:J8h x10)
 (aB:xnU x15)
 (bT:J9P x18 x16)
 (r74:J6T x12)
 (r75:J7A x10)
 (r76:bZa x27)
 (r77:J6T x9)
 (r78:J5P x17)
 (bo:J5C x21 x10)
 (r80:J8i x26)
 (bH:bZa x11)
 (r82:xnU x14)
 (r83:J5u x27)
 (bN:J4P x14)
 (bG:J6w x12)
 (r86:bZa x16)
 : False:=by
 exact Gap74.uci (jYT x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  (b 43 (b 21 (b 10 (b 5 (efF Jhs yKJ (l yCc) ywF ywG) (b 7 (b 6 Jh8 ywH) yWc)) (b 15 (b 12 (b 11 Ji2 (l yKK)) (b 13 (l yKL) yWd)) (b 18 yWf (b 19 ywJ (b 20 ywK (l JYQ)))))) (b 32 (b 26 (b 23 (b 22 JkS Jgw) (b 24 Jh9 (b 25 (l yWg) ywL))) (b 29 (b 27 yCk (b 28 ywM ywN)) (b 30 (l yKN) (b 31 JYT JgS)))) (b 37 (b 34 (b 33 JPZ ywO) (b 35 ywP (b 36 (l yKO) yKP))) (b 40 (b 38 ywQ (b 39 Jhc Jh3)) (b 41 yKQ (b 42 JkT ywR)))))) (b 65 (b 54 (b 48 (b 45 (b 44 ywS ywT) (b 46 ywU (b 47 ywW JlD))) (b 51 (b 49 JlZ (b 50 (l ywX) (l ywY))) (b 52 (l yKR) (b 53 ywZ yx0)))) (b 59 (b 56 (b 55 yx1 yx2) (b 57 (l yKS) (b 58 Jl5 JhY))) (b 62 (b 60 Jnm (b 61 JhL Jkf)) (b 63 JRr (b 64 Ji1 (l yWh)))))) (b 76 (b 70 (b 67 (b 66 (l (o (q (a (k 45) jVi)) (q (a (k (-46)) jVh)))) Jnw) (b 68 (l (o (q (a (k 34) jVH)) (q (a Js5 (v 2))))) (b 69 (l (o (q (a JiR jVe)) (q (a Jj1 (v 1))))) Js6))) (b 73 (b 71 (l (o (q (a Jno jVw)) (q (a (k 23) jVd)))) (b 72 yKT Jnx)) (b 74 (l yx3) (b 75 (l yw6) (l (o (q (a Jih jVD)) (q (a Jj0 jVB)))))))) (b 81 (b 78 (b 77 (l yKU) (l (o (q (a (k 9) jVC)) (q (a Jit (v 9)))))) (b 79 (l yCo) (b 80 (l yWi) (l (o (q (a JiM jVs)) (q (a JjH jVV))))))) (b 84 (b 82 JkZ (b 83 Jpb (l yWj))) (b 85 JYN (b 86 (l JYF) JjR)))))))
  (d 57 (uFK 0x913234) (d 58 (uA 0xa34055) (d 2 (d 17 (uKt 0xc9e42655bcf04703009dd45) (uKt 0xc9e426559d104703009dd45)) (d 35 (d 17 (jU 6328972 0xe4f209d438bc049c3b31a) (d 40 (uEz 0x2cee40ed2f40b3f26088420098bcd32) (uE4 0x2c9f304f6bd278ca100c78420f0fcd3a))) (d 12 (d 36 (jU 6328848 0x727904cfbb82019132301f1a) (d 17 (a8 (n75 [";WQmGRW%:d0Thq7cY|to","&#A{%0IoG<h3tn;fYf0f","s\\r'9q4A}b[YFg3Mn2/C","*:<P(EkPW^+<LnQj6*M3","z1Ru,L|1_9`bJhCABL,S","=S>zdRSGJ|co~R1LpF+Y","zCp9zs@>BOrI?P.`fOGA","a$]&U$0UwrPvL%v.^~wD","6xTdO&c@O)[j]0&aT<ou","'5DGUIOLxfz~CY)1'vh=","dwWt`m4>(SJ)':`qc}mr","9([N`']4\\&UExqSmhP)W","_lk@q,,Tgw{Gl3#YMw=8","=Y#[I,_&JM@X0ERDbH`f","wMT6gNWltW`<,@&lF][2","v_%rOFjxD1#WIes{mYEK","O2v%V0"])) (d 60 (d 48 (d 59 (jU 6328976 0x80e0727904c7cfc8060026479a) (d 61 JB (d 47 (uJa 0x2713c4131eac6349c4c0f000200845f) (d 7 (a8 (n75 ["'c+'di{`8Yd7%iEwv0M*","@7f1X4v]B:T0@(vY{G~m","[Zft:,ig|Ux|vF|]xa_W","G\\W%+;$2v_N#CI??=#"])) (a8 (n75 ["29./oOekX~14.yGH}g[7","=y@%rhr^{.N^whR,K/+R","htsCG[*U37$ROK8?}{9]","Z8]NvyxcBj)6/I003H:$","|yQtVSVTo;c@F6`F9mx_","2RTm4Ca+_xoGF'EU=bB1","od:q#roX?boW\\{7xyUdR","I?.x24#2K$0#/qf'`5`D","%;x+FAyTQ;TH3Y(nMN<6","JjJAC/gu8,/KnV2:?r_6",")P{NOxe;*_r'oD+0|Nmg","OVfH?VR2Az[x.Y`4EQne","E%g1uJSHRA]_;H\\`FqIj",";l8wCvX@vaQXek%/<7^(","UV=1=xQbej#d$G3q]/A^","N8U6GfmRe3Y(%R9J*XXh","s8a|.00+Qn\\Rjo\\n(6Yr","Jel(GJihP&p.[e[}JNBh","BE[nWfBb.mtVNI;H7qYw","LP]jb<ISY/FH<Mv|nzOe","sMwJZSPcI5)Y5RiyDTB#","3gVZU;}X,fCGZIgZmg(J","r3.[9R{JDz7mKK.[];*O",",*y0Bu}6G)tx}lv*]\\4(","zAn/p8<=y,rtf+';p>Sd","s%/cZ)+UB(Wr^chVl;pz","&nmUYR/f@7:%WQY05d}b","C\\:OC<Fog*it~{POt{:3","&R[LyL3AA8'p5Z1$:sCQ","e9|Tt}h1Z1TWTeDlq&3t","h1B8bf#`TtxFvO}R5Lnm","(M%akJ.KnrG9sB^94JJV",".k:d1GsaD7pEcW8d_j+y","H7$FUPWz>F,Wq[NX507d","u/xwTB7[uyCBSJTcY=0w","C,B'X:CPb1DM0i'rJhVz","P}N@`>3kjPdrShg$\\EDS","a=/u4gTs&x.^w(Wt_`_e","7&=IcvWFnKC73NWfYqiQ","tP<(6rr\\;t>VLpCf82G.",".K3h\\,q$Oq9=x5{$/6:o","@p8e|6iP)b7Y0`V"])))))) JU) JT))) (d 59 (jU 7408146 0x1e0f4fb09cfbe8a887808e8a289e123c5) (d 48 (d 40 (d 60 (a8 (n75 ["'zVw~|ooqmKwSI/*v6>*","%uipNvB0P>~;iGjhE#Jm",")'GW&SeCefvnJrR[~:D<","mu@#|yAsNz9VoMt#l]||","U5hg41*opQi#BeI@](>Q","}uP9w:NV'jo$,2v99>M;","ze9tZu#n6UyS.i}k#|/C","~$QKi##8pAimO6}]^V>)","nI)+g;tV.^k}=BOusD=C","\\}2}w7P)uH]F<cWd(KZ<","^87hq%_BcV$emc9I<=15","D#vaoV1EC2n]}ZK95v*=","{^_H#JB'5O^tBirue^C[",">T`su#iEK;^)*9;]\\)7M","+7StTYJR(Qm,Py`Q:wrI","~|M]C_)0AXMQ=E'wBZH$","H=%hr2Y,n?1UGQoX>C#0","G/EIRzN28Yf*I;Liug;4","Otbo3OrxPIM5,'|]T/SG","LHRnAEe:P{BBW4y17|#Y","rwB3j4<}ZD_GQ/R#{nGF","E*6dFtUHE2x=}3R.p7dF","hI\\l*)1=O2a:VE]Q1^a8","3sM`mKq#j6*Bffj}j~~{","uqvqI@l~T~&}MIW(a>1=","ZoRk|?0;4Y1w3JOGUNp+","nH4Ss2N8;Dgc+zk*"])) (a8 (n75 ["K6.MP$G?J32&_@.9B`ib","HI8*Gu.,$*ukKzV`VA<b","q#WGWY4|,Mim1}_(p1wv","6^C6kmI&PfcfAY,&xzC*","Z).VrXY2)b^YVha',Y7v","=mVf1ZWXS](3@m]]0saF","oI^4]s%u}D=ac9if&fc=","sPLNl1b;eH0;eZ|HO[2o","?Su@]a*\\zQESP+DBH0A2","77UArvD6>YyJmVqdh:?[","L/&L##[Vr0`7]'SC=%^_","`s^YQ3n}ekg[LLM_/H*]","mByRT'%6iq@n&oha3w<,","e/h+SY#iao;adE<029L1","5ZU.#nTn?<|{R&2SZ%&x","?N7|3cn99pcMg$d1W([8","q|\\6)0YTjk,3Vj110mMX","1=2CfM^):pD'd[?:AOL,","(g;e6FI)rcla.TdpnYKK","iFLE3nuS7&,>L%4*dURL","}Pw~$HYg[>>aZ+XojbKK","]UMp"]))) (d 79 (d 60 (a8 (n75 ["$|6oRZv5gBt)u~uoa*GH","OnlKS+A=xWLmhh}L6\\5Q","P;7@Zz,@v3Fzd5@[TZYF","|LE,|o.AX?yf@~xhE&xh","sVR3p{xoimOy`F8fga15","fQ4l,11|H7'zA7?Q60B#","8Q/b+fOZX&/N/jqXllE=","sa<WU@`i8ImEUg~2o+$.",">`{*uLNG4@>K^G3jD?JS",")F5N{5R0EU|ZgM.qT//&","09Zw5KRCx6wK,7OfJ1q8","T;.Dh*xO2tW+LVpy^;Et","[kZyY&#5w\\05kB=}Kc,%","V:mAqJ^y@OZ#{#s%z~+R","4rn?5'*C`H5m18R;\\IuL","#Y'#eY0u=jlfh|0?J*%}","D\\LNXS\\X;.Z^I2z8ei%S","io4+(jamS'wGrH7S<tsa","+1O5J/Kk|519IADlYB52","t6f*Tpau:fK[E`{$&JV{","tx,<O[:LtPaQ8v@aFN2~","U3#ygRYYFFEdIN4NMj$S","XhZTdW7hv=M)_VJ'~M6l","T{ouAtgg:Sp{YJ6wL.Wb","E{@nWA0,5x{r``Sn\\%p5","4|rWZNypvwo$4ycKqmxo","Hc_dV':]X#B#DboxkU^^","*YE:R&l],V_nW>ALq<e>","Y(MKLXtd?EP0[;pgsl?m","9k/jhwU|2G+s>)o82/KH",":T<2Jbu+D0~#(5v/p^W:","%Za(u(,u]_&LiG=o`"])) (a8 (n75 ["0G;:SL\\I],]uRLWw_j$\\","AYj{KO?R{VMK=BXv.Ea3","|Kd[Wq$B@Y=wcsKj&[MJ","?q&uk2t>iQM:6>:=85c;","T8vBi(2T)cA@B*co/,x?","Mo|Od`Q[~vV?E6`LWnAa","0=#DJydOFxukV5<Wp(Zi","b?+QosLKqr`C;?@_tFJT","CzY;v=AV(8+W@r)c%WP+","y\\aGffxUqg?L~shzdMm)","(>X*rABWb0/+S@9L2Z=3","XjO<8Xj@00W;/5bu+xdt","^Xd7C`qN$oTru.4WRQte","Z/wqmn8bbwQTb1LV<V2Z","DMM7%S0mE`=n[r919rT,","P8yQ^8_nu,9K>m[zAQ%4","P.^Bi6$XLt%.=U(c&Gx>","ec;f4%jfY'T{ArqRl'd*","\\_7_<=K.:+c)Su{gtrZJ","Yq}o}HCi?/3i+(GHj(^1","@&_ZN^47DylMc$|M]9Z#","j_o}6(f@UWIo,<lvskJ/","7WOtN\\m4'NztDg*<HNe0","67[G1Nq\\w~UxRai0:8v(","A^Z3{v/'j=pl&jA#o=8]","^YXx$X/tK8^&qI?`GJr:","A_i<7L);]`Ps\\++xN4v0","O`LLBB[<Bc$zw1#=`*5b","j`<eKfN9KpsJ{p/DF[/}","UT|e$:\\m&|gy@(1qA*$b","Lz<Om361};wZZ6uy2'jT","Fg$xu_gH.[/'f0uXvKg;","HK&^6F?M'q#T:dcUNU5j","oQs`t/rS&5\\#5]LZ'18N","ih8j.)f"]))) (d 63 (a8 (n75 ["*}=@[[*p)w%mjn]}A+dL","]@p0RUjOi=3=w31Bk(rw","1Z?*4(&PmwCG0QU}CN0<","vO(MeY4PgE7[$~r_p$_9","tmF2qB*%BC>+Fmj'?dO\\","=Lra_a_CcER*fr}K##.{","eVI7u=r?$;`x~=&A{.G)","j=pi'_\\N.0#9^P'Xg*P/","BWL\\3w2=#k_2rKzp|nn|","#X9+Mf/XC;7dm&jk&#lT","\\Xgql.)>H`lkS&7_1$@@","~UB&H4|2(6\\WQrDMiFx+","*4>k,}'Te~3_?EzL*]fL","k:hj9Bx6~wOTa1vO+=E\\","8E7y(zjnxWX[[P`6X;Yt","e]LE^weGcK2)^Ei#ryFg","eR*XG.%aIndh_';,F1fu","snQP\\*'B{J+'%+#+t=^7","tUhRKzh[(Mgi9w_IOqGG","Rc>wpKQ]K3a=?CwB3.1A",")14vKcpJ/Vc:[<f8by|Z","k0Do3?Mn2Hvwja?#W,,=","i`tD*9kg\\(Yb:G>[Zpq}","`Kj,P,%y].7hNF[U2OTx","yY7I}B/[078^lreP+LCm","aM`9a3(r\\L\\R[)eU?K;2","^$lE\\R8nDt36;h;Gy*F0","WTs*QyV"])) (a8 (n75 ["%|i^\\xxO5N4@f]=b.Q'<","Ntw,~F@r`S=46E?'iLmM","Q<K{kBL,:R7oh;?z|>:e","=g]~b\\S883zU}uiga=`n","Ijz%F5R9~vHu09SP58;@","FO)4{oP27p4N~{O9?H29","rv6d3DjWK>|+?<|l71Dn","T{i*'/TWQVSRtaP^1cTN","BCRJ2|&8v|JpcE4\\q::L","RC0j7q2/;G'@>G)mf2}J","hy:Y0e\\lS@kLH}#\\b:&=",".BkYE8h.dq:zz`U+)%=:","jpe9+jN>w;9$ex\\|\\|?Y","r;G=mot^OwID0~o=.~KZ","z(y=B0xUr]ttk1[fic%8","|kwCm.S9<{@v&DH'`|:7","vR]G)OVJSwP.EM*gqK:/","39n5F_BDqtJbHj6p?n"]))))) (a8 (n75 ["/rH}bAd3k;[F{FLDsIBu","94OO:,mG4sW.[{WvZ4[p","/%)r%B&sn+[^n)g:pL,<","YuA':vHMxRLZ?8F4/02"])))))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨aw,⟨r16,bE⟩⟩,⟨r18,⟨bt,r20⟩⟩⟩⟩⟩,⟨⟨⟨⟨r21,bx⟩,⟨r23,⟨r24,r25⟩⟩⟩,⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨bP,r31⟩⟩⟩⟩,⟨⟨⟨bJ,r33⟩,⟨bS,⟨r35,bQ⟩⟩⟩,⟨⟨bK,⟨bM,bq⟩⟩,⟨r40,⟨r41,bO⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r43,r44⟩,⟨bF,⟨bB,r47⟩⟩⟩,⟨⟨r48,⟨bC,r50⟩⟩,⟨r51,⟨r52,bD⟩⟩⟩⟩,⟨⟨⟨r54,r55⟩,⟨aA,⟨r57,bu⟩⟩⟩,⟨⟨r59,⟨bI,r61⟩⟩,⟨bU,⟨r63,bA⟩⟩⟩⟩⟩,⟨⟨⟨⟨r65,r66⟩,⟨bL,⟨r68,r69⟩⟩⟩,⟨⟨r70,⟨r71,aB⟩⟩,⟨bT,⟨r74,r75⟩⟩⟩⟩,⟨⟨⟨r76,r77⟩,⟨r78,⟨bo,r80⟩⟩⟩,⟨⟨bH,⟨r82,r83⟩⟩,⟨bN,⟨bG,r86⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def ai:=tree85 d (fun i=>[Jo,Jp,Jq,Jr,Js,Jt,Ju,Jx,Jy,Jv,Jw,Jz,J0,J1,J2,J3,J4,J5,J7,J8,J6,J9,JAA,JAB,JAC].getD i Jo) (fun i=>[(uFK),(uA),(uKt),(uSL),((fun t=>jU (t%268435456) (t >>> 28))),(uJg),(uSr),(uLR),(uJ),(uC4),(uS),(uDl),(uM),(uWe),(uHg),(uEr),(uSN),(uQn),(uCW),(uFW),(uDW),(uE5),(uMI),(uGk),(uGQ),(uOh),(uHx),(uHh),(uMD),(uTW),(uZu),(uQT),(uBK),(uUq),(uAo),(uG),(uU6),(uAe),(uDK),(uJj),(uBv),(uCV),(uZN)].getD i (uFK)) (uFK) 7 5 6
theorem qPO {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:ℤ}
 (r0:J4C x22 x21 x28)
 (r1:x_z x22 x21 x28)
 (r2:xce x21 x10)
 (r3:x92 x21 x10)
 (r4:0<=x23)
 (r5:xK9 x23 x28 x10 x8)
 (r6:bZx x23 x28 x10 x8)
 (r7:xce x23 x12)
 (r8:0<=x24)
 (r9:xK9 x24 x28 x10 x19)
 (r10:bZx x24 x28 x10 x19)
 (r11:xce x24 x13)
 (r12:x85 x25 x17)
 (r13:x85 x25 x18)
 (r14:xgy x25 x17 x18)
 (aw:xcJ x18 x31 x14)
 (r16:Jd5 x3 x4 x15)
 (bE:J8X x18 x16)
 (r18:xb9 x8 x11)
 (bt:0<=x8)
 (r20:0<=x19)
 (r21:xAz x8 x19 x26 x29)
 (bx:xcJ x28 x26 x17)
 (r23:x9j x28 x26 x17)
 (r24:x92 x21 x28)
 (r25:x85 x20 x22)
 (r26:xAC x29)
 (r27:0<=x0)
 (r28:xvq x26 x9 x0)
 (r29:x9j x2 x9 x18)
 (bP:J5G x28 x21 x10 x8 x3)
 (r31:Jb1 x28 x21 x10 x8 x3)
 (bJ:xvw x26 x17 x8 x3 x12 x2)
 (r33:0<=x17)
 (bS:0<=x18)
 (r35:J8Q x17 x21 x8 x2)
 (bQ:0<=x30)
 (bK:x_v x6 x26 x17 x20 x8 x3)
 (bM:x_u x6 x26 x17 x20 x8 x3)
 (bq:xKI x5 x26 x17 x4 x8 x3)
 (r40:x_y x5 x26 x17 x4 x8 x3)
 (r41:xKF x7 x26 x17 x30 x8 x3)
 (bO:xgy x5 x7 x6)
 (r43:xgy x6 x5 x7)
 (r44:J9Y x18 x31)
 (bF:xAB x18 x31)
 (bB:J8L x17 x3 x13 x1)
 (r47:J7f x9 x25 x1)
 (r48:x9j x18 x31 x14)
 (bC:0<=(-1)*x3+x4+32*x15)
 (r50:J8M x16 x27)
 (r51:0<= -1+x20+x9+(-1)*x26+(-2)*x11+(-1)*x1+(-5)*x27)
 (r52:bZV x16)
 (bD:bZV x11)
 (r54:bZa x10)
 (r55:(0<=(-1)*x18+4*x16\/0<= -1+x18+(-4)*x16))
 (aA:xnU x20)
 (r57:bZa x12)
 (bu:bZV x3)
 (r59:bZa x15)
 (bI:bZa x13)
 (r61:J4r x23 x12)
 (bU:J4r x8 x11)
 (r63:(0<= -43+(-1)*x4\/0<=42+x4))
 (bA:J9u x28)
 (r65:J55 x14)
 (r66:xnU x16)
 (bL:bZV x26)
 (r68:x_x x16)
 (r69:J6v x17)
 (r70:J7d x10)
 (r71:J9P x18 x16)
 (aB:J5P x17)
 (bT:(0<= -42+(-1)*x5\/0<=41+x5))
 (r74:J5u x20)
 (r75:xnU x18)
 (r76:(0<=x11+2*x16+x17+(-1)*x21+x25+x26+2*x27\/0<= -1+(-1)*x11+(-2)*x16+(-1)*x17+x21+(-1)*x25+(-1)*x26+(-2)*x27))
 (r77:J4P x14)
 (r78:J7d x17)
 (bo:J6T x12)
 (r80:bZa x16)
 (bH:J8h x10)
 (r82:J7B x2)
 (r83:x_x x3)
 (bN:J99 x1)
 (bG:xnU x14)
 : False:=by
 exact Gap74.uci (jYT x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  (efAY yKJ (l yCc) ywF ywG Jh8 ywH (l yCd) ywI Ji2 (l yKK) (l yKL) yCf yCg yKM (l yCh) ywJ ywK (l JYQ) JkS Jgw Jh9 ywL yCk ywM ywN (l yKN) JYT JgS JPZ ywP (l yKO) yKP ywQ Jhc Jh3 (l (o JiG yWk)) JkT ywR ywS ywT ywU ywW JlD JlZ (l ywX) (l ywY) (l yKR) ywZ yx0 yx1 yx2 (l yKS) Jl5 JhY Jnm (l yWl) (l yWm) Ji1 JRw Jkf JhL (l (o yCe (q (a Jlo JfX)))) JR9 (l yWn) (l (o (q (a (k 21) jVz)) (q (a JrT jVu)))) JRr Jnw (l yKV) Js6 (l yCp) (l yWo) (l yx3) (l yCo) (l (o (q (a JoG jVE)) (q (a (k 41) (v 5))))) (l yWp) yx4 (l (o (q (a (a (a (a (a (a jVG Jgc) jVT) jVx) jVv) jVV) Jhq)) (q (a (a (a (a (a (a JkW Jgj) jVg) jVW) jV9) jVs) JhE)))) JYN (l yB5) (l yw6) JjR yKT (l (o (q (a (k 13) jVH)) (q (a Jlm (v 2))))) (l yKW) (l (o (q (a (k 16) jVe)) (q (a Jln (v 1))))) Jpb)
  (d 52 (uFK 0x913031) (d 53 (uA 0xa14052) (d 1 (d 14 (uKt 0xc9e42655bcd0470009d943) (uKt 0xc9e426559cf0470009d943)) (d 43 (d 14 (d 54 (uSL 0x444e01315c00472b11) (d 55 (ai (n75 [")/?h].J>2G2XpU~A5C","UIW0;YYfg8_.otil#e","s22ekI$Gne^>bE/^yi","\\7/s2O==IgEq)N9B%`","|,bZrG'V\\AyHQH9*bu","Hxh3P(ZD2Rei4P"])) (d 30 Jo (ai (n75 ["(@f/+&5hK_t87n;lF\\V]","<m>5.(\\Kuo&sPa3hx7x>","5&=3$um09<#u3ic&6]qx",",C8B)3Ek/{so`.tfuj[J",">Bych`3TZ3WW,rCAYCo$","GG=.e1v\\OQWx7;Cp/uh0","E&VtH[\\N{;il6zjn^=>o","'&#3%@Bm5\\5N{AgrBvxL",",$_<]UryTY[x>t}eLGgM","~=zziv%Hc>,J<]X4YYyQ","0)m;Yh(abnJse'%dh~wx","<VM6O6\\nh&q@/#wx6{n5","zLw>*%A%J{.]_;92q6vR",".n,(UeV:HR|8j9ZI?4QB","$8ZmsG{#;fZQTZc,t|}l","KDcH(_EFtBz9SPCnM(;D",")K(%{G.\\bF2Cyl+YG/Gj",":^~Z.Vk'm9I_f|R=NJ*7","bZ^z%n,<T{^c>j5*1WxV","v'L7J]IBYq)4g58.jN&J","G1bSN*=FeGszIjFGFn8w","PakPNv+neYBXt:3^M(_*","6'lExlZ{|=`YIK0{xz;=","yG+'TBX3j`gR^p5sQaR8","]o'?M0]\\+$=r;W>SIfBP",">M#Z>UHSJ2=?=SrUTc{^","TMJvyWJCd@uy7?f9uJ)t","v0]|GL?EeD3Ua6MQ&\\:=","CBXw0HR(06fSXH?c8OkT","lBImxcE5vE+&{LK]Y8r,","[A+Fp@>awZ}fOy%Lsx<4","&B8vz6Of*O"]))))) (d 67 Js (d 54 (uKt 0x5916c9e426559d1413d58343) (d 30 (ai (n75 ["kMi26xkH+#HB:JDt`gS(","KlwWa{B@*{XGbK>=Y'^n","[1'N$`w%(zN#p;F^kRdf","g;o.W5.{]ly%cz~CPy;m","<TFd'#1/P[^U1oQRPC]J",":A}y2n)]a98|w,c*a}Op","w6xx/)7P$>V#kasS;;$H","|?i'C$UWZ'R~w3*)MCuk","bIx[8M9[p|(BYNiw{4..","V(*X<Vb}ht{Z1=7.YSr8","~]iq;n8cO1H5l8&B]Nfv","y<2w9Z(CDCLT)z7iT#y@",")Cly,U[mEuESCTMqFQcC","$S?m~gV_2LZIu/Y.0w`B","(G|)?Zb43[JT10R@1Wx2","8Df\\?|GRTY>)Bh[9E108","'^z}Wget?RO6b6`ZPMLA","Sb1e+"])) (d 76 J2 (d 57 (ai (n75 ["%#%)I~m5WkotXRIVG1?$","T9XT%Fqy$rtBz#eXNUnr","gI:EwbH*q.0`4neRqd~H","NZ1rT{HF1(LF:.iidJL*","`Wb?>9%WTK&jg)|6SxY@","nDx.};0n}5iVF$#`(kPh","&<R1POV*[z@>(DVjb]@&","@+${.9fX:z_@pt6\\G7uH","p,`fjP>m]MMN'M@J:\\<X","w$3Vg9s%5aF0>:zcCyYs","5]=y?%'SLmR)cW#7N29{","8wne@;j6((HLT}d5;a_A","?A5DW/$$9Pw,#v,5EvDF","3RnvZ%K}C&gP[n.1TK\\s","E%8?xFz`a+tmai&urKk,","2_z3ceS9OUyR+8{11ad@","53BZAKE\\0J]1lC2v7%5s",">E*gn(4>a`XGdQHu}~C3","yD^=Ty;]ON,HZOMVNv(G","aRLE^/dL>89'dJxjI,Xd","8$Y<Z3W%/j#'9mZ?s{7E","2$:K|/"])) (d 6 Jq (ai (n75 ["&8kfW}guL(r&_;ay[55e","]oFDj)v(a~|$B4n@_V?T","Ofar0[B]W)o+,,^<M0P?","2#{]8C\\p,?;|03f6WJ'M","iyVM0_Iz8N][uy~dO([N","03dvneXJ:zB0bI6%7x7b","Ff4C;JqD^gzw$5fErKPc","H)4[*8>zQ;7Pwr[WLIK4","]g.%}k|v.A|Xjg=k)GC_","<h08(`f>U?d?+[+iUt$k","Mp,SkKsTRi%ScCn~U`.B","a=Y@dgm'<NPDVci&p`{w","(4J2l=sJmSEC$8gMx>NU","jhxrM'rSK\\Y:pzvhga2v","?,g_~SZD86=n@4`x6\\i5","A,)AKA,='QvWTPb22d]Y","W}afBjH'#v?ru},`,B_<","XJ=4>;=6Zy(c}h$VR;r%","4q_7Sq2e`:@#b9xXInV;","7<<4;*%sB#ku_@0/_@VC","V>R+'@=M'&p3hK,/_jwY","7o>fBr;a|ijaduc3s]se","lYN`+b%MDI?Vg6U=,A*1","xuF#JJvK__,j%_i*wEUW","J=.:02`g?UifS(WF)6IW","kkDY2EpBLYIY/3@Xyt|8","<B3&Tt~j=Oc~pWx$ha\\>","5~1F3nm/ows~Wvocd/\\K","3_VrlGTUK\\%wW:8H8F}D","WqCGEs9`,]3](5;L+XR4","lD_E>=ghKSmV'6scUi>)","f&>hbcX*z;9juhfm#`p5","dFS8_MSau*5<*[gLc:68","m_vbv/@2t9]ISSTJ\\GeJ","0q9@Or5+XybAK'mxR<IG","Hmq@=.RcHcD^Mv]N1_xH","1|{SL_mp\\2&=vh2hIk.j","?KldMnTe?@|9n%5/$'v2","H$^F"]))))))))) (ai (n75 [";{Dv5.dd'MH~Gg32RJ","y?9S58NG,(WTXh{zB}","N\\3wtBH+KWuXW+}sl[",":y`]|?a({b1%ci#{7J","kJiSBE=D\\$n2:i%"]))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨aw,⟨r16,bE⟩⟩,⟨r18,⟨bt,r20⟩⟩⟩⟩⟩,⟨⟨⟨⟨r21,bx⟩,⟨r23,⟨r24,r25⟩⟩⟩,⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨bP,r31⟩⟩⟩⟩,⟨⟨⟨bJ,r33⟩,⟨bS,⟨r35,bQ⟩⟩⟩,⟨⟨bK,⟨bM,bq⟩⟩,⟨r40,⟨r41,bO⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r43,r44⟩,⟨bF,⟨bB,r47⟩⟩⟩,⟨⟨r48,bC⟩,⟨r50,⟨r51,r52⟩⟩⟩⟩,⟨⟨⟨bD,r54⟩,⟨r55,⟨aA,r57⟩⟩⟩,⟨⟨bu,⟨r59,bI⟩⟩,⟨r61,⟨bU,r63⟩⟩⟩⟩⟩,⟨⟨⟨⟨bA,r65⟩,⟨r66,⟨bL,r68⟩⟩⟩,⟨⟨r69,⟨r70,r71⟩⟩,⟨aB,⟨bT,r74⟩⟩⟩⟩,⟨⟨⟨r75,r76⟩,⟨r77,⟨r78,bo⟩⟩⟩,⟨⟨r80,⟨bH,r82⟩⟩,⟨r83,⟨bN,bG⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def a9:=tree85 d (fun i=>[JI,JAD,JAG,JAH,JAI,JAJ,JAK,JAL,JAM,JAN,JAP,JAR,JAO,JAE,JAF,JAU,JAQ,JAV,JAW,JAX,JAS,JAT].getD i JI) (fun i=>[(uFK),(uA),(uKt),((fun t=>jU (t%268435456) (t >>> 28))),(uEz),(uCJ),(uGG),(uF),(uGH),(uZt),(uEW),(uEu),(uCF),(uNx),(uAc),(uGL),(uB7),(uB4),(uMe),(uJh),(uAV),(uAS),(uCT),(uJt),(uOY),(uCn),(uWf),(s 4 7 21),(uLR),(uWE),(uAX),(uBA),(uFi),(uJj),(uEv),(uBK),(uAI),(uDR),(uAv),(uDL),(uG),(uB),(uAP),(uCi),(uL),(uDQ),(uAD),(uJX),(uBh),(uAG),(uCG),(uWd),(uA4),(uLF),(uA3),(uZv),(uAZ),(uNg),(uDr),(uUj),(uAa),(uJ),(uI4),(uMP),(uS),(uPx),(uKf),(uQ5),(uM),(uG2),(uTE),(uI),(uK9),(uAm),(uBP),(uFY),(uDz),(uBQ),(uFW)].getD i (uFK)) (uFK) 7 5 7
theorem qPP {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:ℤ}
 (r0:0<=x22)
 (r1:J4C x22 x21 x28)
 (r2:x_z x22 x21 x28)
 (r3:xce x21 x10)
 (r4:x92 x21 x10)
 (r5:0<=x23)
 (r6:xK9 x23 x28 x10 x8)
 (r7:bZx x23 x28 x10 x8)
 (r8:xce x23 x12)
 (r9:x92 x23 x12)
 (r10:0<=x24)
 (r11:xK9 x24 x28 x10 x19)
 (r12:bZx x24 x28 x10 x19)
 (r13:xce x24 x13)
 (r14:x92 x24 x13)
 (aw:x85 x25 x17)
 (r16:x85 x25 x18)
 (bG:xgy x25 x17 x18)
 (r18:xcJ x18 x31 x14)
 (bu:Jd5 x3 x4 x15)
 (r20:x_w x18 x16)
 (r21:J8X x18 x16)
 (bA:xcH x8 x11)
 (r23:xb9 x8 x11)
 (r24:0<=x8)
 (r25:0<=x19)
 (r26:J4n x8 x19 x26 x29)
 (r27:xAz x8 x19 x26 x29)
 (r28:xcJ x28 x26 x17)
 (r29:x9j x28 x26 x17)
 (bT:x92 x21 x28)
 (r31:x85 x20 x22)
 (bL:xAC x29)
 (r33:0<=x0)
 (bV:xvq x26 x9 x0)
 (r35:xK7 x26 x9 x0)
 (bU:xcJ x2 x9 x18)
 (bM:x9j x2 x9 x18)
 (bO:J5G x28 x21 x10 x8 x3)
 (bt:Jb1 x28 x21 x10 x8 x3)
 (r40:xvw x26 x17 x8 x3 x12 x2)
 (r41:0<=x17)
 (bQ:0<=x18)
 (r43:J8Q x17 x21 x8 x2)
 (r44:0<=x30)
 (bH:x_v x6 x26 x17 x20 x8 x3)
 (bD:x_u x6 x26 x17 x20 x8 x3)
 (r47:xKI x5 x26 x17 x4 x8 x3)
 (r48:x_y x5 x26 x17 x4 x8 x3)
 (bE:xKF x7 x26 x17 x30 x8 x3)
 (r50:J6B x7 x26 x17 x30 x8 x3)
 (r51:xgy x5 x7 x6)
 (r52:xgy x6 x5 x7)
 (bF:J9Y x18 x31)
 (r54:xAB x18 x31)
 (r55:J8L x17 x3 x13 x1)
 (aA:J7f x9 x25 x1)
 (r57:x9j x18 x31 x14)
 (bx:0<=(-1)*x3+x4+32*x15)
 (r59:J8M x16 x27)
 (bK:0<= -1+x20+x9+(-1)*x26+(-2)*x11+(-1)*x1+(-5)*x27)
 (r61:bZV x16)
 (bX:bZV x11)
 (r63:bZa x12)
 (bC:xnU x10)
 (r65:bZa x15)
 (r66:xnU x17)
 (bN:J6v x17)
 (r68:J9P x18 x16)
 (r69:J5P x17)
 (r70:J4P x1)
 (r71:xnU x18)
 (aB:(0<= -1+x8+2*x16+x17+(-1)*x21+x25+2*x27\/0<=(-1)*x8+(-2)*x16+(-1)*x17+x21+(-1)*x25+(-2)*x27))
 (bW:J9u x10)
 (r74:bZa x13)
 (r75:xnU x16)
 (r76:xnU x26)
 (r77:JdV x3)
 (r78:bZa x0)
 (bo:xnU x15)
 (r80:J6w x27)
 (bJ:J55 x14)
 (r82:J6w x12)
 (r83:J7C x7)
 (bP:J6T x17)
 (bI:x_x x14)
 (r86:J7B x26)
 (r87:xnU x27)
 (bS:J99 x10)
 (r89:bZa x16)
 (r90:xnU x11)
 (bB:J4r x8 x11)
 (r92:xnU x14)
 (r93:J5P x26)
 (r94:Ja8 x10)
 (r95:J5u x27)
 (bq:J8i x2)
 (r97:J4P x14)
 : False:=by
 exact Gap74.uci (jYT x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  (b 49 (b 24 (b 12 (b 6 (b 3 yWq (b 4 ywF (b 5 ywG Jh8))) (b 9 (b 7 ywH (b 8 (l yCd) ywI)) (b 10 (l yCe) (b 11 Ji2 (l yKK))))) (b 18 (b 15 (b 13 (l yKL) yWd) yWf) (b 21 (b 19 ywJ (b 20 ywK (l (q (a jVZ Jhu))))) (b 22 (l JYQ) (b 23 Jou JkS))))) (b 36 (b 30 (b 27 (b 25 Jgw (b 26 Jh9 (l yWg))) (b 28 ywL (b 29 yCk ywM))) (b 33 (b 31 ywN (b 32 (l yKN) JYT)) (b 34 JgS (b 35 JPZ ywO)))) (b 42 (b 39 (b 37 (l (q (a (a (v 2) jVC) Jgo))) (b 38 ywP (l yKO))) (b 40 yKP (b 41 ywQ Jhc))) (b 45 (b 43 Jh3 (b 44 (l (o JiG yWk)) JkT)) (b 47 (b 46 ywR ywS) (b 48 ywT ywU)))))) (b 73 (b 61 (b 55 (b 52 (b 50 ywW (b 51 (l (q (a (a (a (a (a jVF jVV) jVT) jVa) jVA) jVP))) JlD)) (b 53 JlZ (b 54 (l ywX) (l ywY)))) (b 58 (b 56 (l yKR) (b 57 ywZ yx0)) (b 59 yx1 (b 60 yx2 (l yKS))))) (b 67 (b 64 (b 62 Jl5 (b 63 JhY Ji1)) (b 65 JYp (b 66 Jkf Jr8))) (b 70 (b 68 (l yCp) (b 69 (l yx3) (l yCo))) (b 71 (l yWr) (b 72 yx4 (l (o (q (a (a (a (a (a JhB Jgc) jVT) jVx) jVv) Jhq)) (q (a (a (a (a (a jVA Jgj) jVg) jVW) jV9) JhE))))))))) (b 85 (b 79 (b 76 (b 74 (l yWh) (b 75 JhL Jnw)) (b 77 (l yWs) (b 78 (l yWu) JjX))) (b 82 (b 80 Jnx (b 81 (l (o (q (a (k 8) jVm)) (q (a Ji8 jVX)))) JRr)) (b 83 (l JYF) (b 84 (l (o (q (a Jj2 jVF)) (q (a JjP (v 7))))) (l yUs))))) (b 91 (b 88 (b 86 JYM (b 87 (l (o (q (a (k 13) jVs)) (q (a Jlm jVV)))) (l (o (q Jri) (q yJD))))) (b 89 (l yWv) (b 90 JjR JRb))) (b 94 (b 92 JR9 (b 93 Jpb (l (o (q (a (k 7) jVs)) (q (a JgY jVV)))))) (b 96 (b 95 (l (o (q (a (k 19) jVD)) (q (a Jp8 jVB)))) (l yWj)) (b 97 (l (o (q (a JiM jVH)) (q (a JjH (v 2))))) JYN)))))))
  (d 61 (uFK 0x923435) (d 62 (uA 0xa54057) (d 2 (d 17 (uKt 0xc9e42655dd10470300ddd45) (uKt 0xc9e42655bd30470300ddd45)) (d 52 (d 38 (a9 (n75 ["DTo'#5hbWjPrLq'OcXn}","6LJ4aJHG/7_eMPU9g6)^","?(n~/@(T`&Kn,Zn;Z~1f","M0VM|{5`<n%>+mhOqJY6","'9t((S=XjZrw@Oz5@UD8","E&=r~cb.$/_dqng.J?|u","5uwd$^O8Odq@^(H$|+fY","n\\Gr(`e^_A&SQ}1t5kL9","]CKf`%g.xo.04+vW/?qT","K[JYF\\NFd[WEp2=vKIDR","]2?px5o=q$gk*9u&>iJ*","c@r{BW5>sflOoQTalwda","%1&'Jk]dzG?=#yVDU(Xy","uP'{]AN}dCs6sgBBWXf/",",wxv3a<`2qgUmU;qVr#F","iLC5|vZI[^t)cp6TUcGY","9nu[d~^4,P?mv(d3<^CD","x(p5HkGa7Ejn`2u2B9MC","^2i3;S&ZI(;>*ndjZ[LF","IS^CDmYpZb@LVp#j\\n[_","X$?jvM(7=`[8xGN}rT)W","uKBT5F(d}|8o5(1sLQC7","^z_4xB?u#<Xdq}Lx_hQZ"])) (d 65 (a9 (n75 ["*y:a#FO'jfM}Kks{f0","6?$dP/8h0NFT]:4Cq6","QLT9hi^<\\3@I'qUp@0","F*F]\\SRD}YZyDkjjbS","{[<one>3AP)a551Xf$","][AzI<:1~R=p({Mpi?","OTZNs^rV00%Yr:1De5","q}0zT|F^3Hu&tWE]Ak"])) (d 72 JAD (d 67 (d 51 (jU 6328967 0x2fdb8803cc64f) (d 17 (a9 (n75 ["<6o(C`T(HmC{p?97T;0a",",c|K>#7g@ZjJs=<+2|<8","Z<z`Q=l*$D3{pVI9$z>m","Dp?W;_g/LK09E*:A5>7F","Jrk3NT0g3`Z8_^p#kNhD","NIUEk(yNP86\\j~crsC[/","c6y%hMJczQ'V&C.U6>o|",")){vvAbB*#*y4*4_XYE<","HM\\mmDM_Xs~{/m#1Z&9V","e3G(fp+3(*X'A;NbKx]\\","Jt9CTEZJTdWl/(7Hm/UZ","60]'KgIoL+xaYI2zQ]Fu","Z6%:i]_[xG,tK;g%1Yt|","4*%w1(=Ff1}+O`]~_Q_W","JI:#X64<OXvAC~5/0)kc","f`DkcXSr'(zt:4jMD\\f4","Qv/eHf2@2&AFHn2{tH$6","\\rA7KMJ*Rfk|`aY#VQBA","\\bJBO`Fc|,/QL9#{m{=T","u*Dh17qCpSln#sh_udOU","v{tc>GA]_px[F3(|B~v,","TPSy9KG&<>BWhqHHpsa8","00(RyYI9WbJ<I)6E*19R","U]6|W>M'QzI`xJr}_uP]","_,KtX.sR7./+_]vKlUWx","QS'F]zi%?9{{,eFN\\6*1","kIb+OlR0.ITDyaUQ3w.<",";F4sMt{xDDoYUu[`?M_k","{?m"])) (d 43 (d 7 (d 12 (uJt 0x3fde4f0809bc9ed34489e09bc04ea2965ae4f644e89d001f044da) (jU 9568540 0xffe6388031801b74e8c8af05684205760c30658946e457453440ba1480c2)) (uOY 0x1fef638806322668d091fde647a70e58d26c10f323f457b70e8cb2)) (d 77 (a9 (n75 ["HiZP8=?YCSN'dr5euxG^","~{6Th>f]q?e2HW%r`7OV","P7C,gAOtIJ'S\\9PJ`967","vnIloWAF>fG%`1g7ZG%i","W?'\\g|&'nXv,~YQS@*8=",">_kF`5~v{^KN;:HDu^E_","it8{3/Rulqa5}F9SSy5O","fO0XUvtEiR4FFp_+bAVo","v1~0kOgpZMVY%':aF+6E","(Yr/C]JQ\\ahSN4FP>9W5","dB6pf]z0@MhU6jMSvMLV","+E29>[D^{q0g2lbwr\\WH","(E$Cr+D%iwhK~P=#F"])) (a9 (n75 ["+X??PTZIj\\nR0M=EBX^H","/smI@}9^S/nl0s+=T|x0","QKJG}.9a5YLk2b7;6C</","T>>YI,uw.A_A2.nfo~X`","RBSCpjL\\qds4;uXG8K>Z",":>Y);ZCy?o`q@gj_q^`o","DjIScG(c^O6<>SCJ**:F","(gn:2fcD>6*#rrEm3n{2","',w~}rxYm#upr=zY|@kV","4B7,JEdQh+/NVoQr_)oV","0,$ZJ]x`8_JOcOo/M0=U",";(Jcr3asuyKKq3nqCT.z","Bfo/{Y[#P\\ryx:DggnvS","nH4UVY6MDxlXH(m`pfww",":uXsA(I.GSSRn%<JM?FX","O'vD=:gm9*f67pZ~5o*}","etEXx)i'8lm:ls;'a'i$","^fG|>pI'Sny]rUm,z5X,","KnuhP4jOfze'yG&Pr*(E","CDMy[2'zpkdX$dHF$'hE","l%zumsS1Zb0,cxRp0{0D","|FIps0Q<0f'mXWbVnO7d","X9<N\\84.'d9.~?>p<t7`","Zhj]k^ti;@pe8jn/VW@f","WVG;NqWkj{}'t|Dx(Vmu","RZWTqsmv,E?gom/]0oms","=@>H#1'HLXdDVMdvC2E)","X]1Bd@s6`:JZD4z_|j2[","V5.6qlis`m+@>TbIHQ]O","Sd9@hi*txINsrUnnoeug","_rgNP(C(~n`iH<fjdh]&","bm|i$q^b\\yr`m}*f4t@a","rTv~Xw2>J|B2Fr^iO_EN","9s]L]y{IyJg^SA>[7#'5","h$WgS{PwEdoX9Ub,G'Za",">22JZI9'ZLVC@;W4|H%+","YcA[L.uUHLRgmO/,];[S","4<LQ<U[#kWMfG5xOW3QH",";<SYRQ3x8Ftj)VfcCPWG","iH}>*X=}?Y/l4&kr'lrz","LVI8T7Nv(1e`y9Oj=D}b","pW9qf3.py0C{e%qu};%/","3J.W]zt\\z1{y|}B_5UO#","Z\\)K]Jn5"])))))) (d 43 (uL 0x2beb) (d 63 (a9 (n75 ["%'duU&cNP[g:v@Qfk/T1","eg^Cb8}yYjiYeKEK104l","DPP@{H1Q0:GCVTbwr6S*","O^|Epa|C.^[/FI0]U}u@","%,?>%M'mK2dp1\\_Ng6hv","nk0`%[yeh1)v^mql6wZM","::Y,:YX39k3'8Hg[2bq2","R;>1GJ$%dTHybIMOs8GE","wUM*#?ZQ57GwU8f6T<x*","q=$n*3Iq++C>&{^S$}nW","I&Bas1([x1g@`Xoa5;b&","pgPIxT^;'umC.Up'NMUL","81B/TP_Fi0QA&,hQa3j:","~&YRIW+l,8Y\\T}u/g\\wm","L(um3nWGm@vD{_s`~W#4","r?O3=,RH\\*T:Nb1o*De1","uZBO8|7H/blI58[>=F^_","t.UK(=XtM+D&^QuMiAT>","a_yf{nisC(Fzk?~BTTwk","z7'<hBV,^]'YrI)|Vj1M","0+|TA%jd`l8Hyt}80QV$","[}n=xYhh^1TLX^@2Q)U`",">2*:$)p\\9VkI_9lztw7/","k%Qb^X<igP6'}u?yf|r^"])) (d 51 (d 12 (jU 10654108 (n75 ["':]=Z#;/}EsdUS","T%&TLIL}0'_6$A","Vw=yMx&q$(h)9^"])) (jU 10654108 (n75 ["MK0>:G%\\:\\*YFBO","$t0bOzQ;=K$^3cG","=teH4SGg\\yFK]"]))) (d 12 (a9 (n75 ["=[Ya,sb8B`Vk9wE,']Jf","HeUL(w@$b95U3D7jpg6Y","y|aZkC#t_jt^o)U%(_bg","359=&Y{AEFxczL.%^aqD","18YRj_Wq6[`^*ke]7d4a","KrW)D*A*]iPz9iOm_|uF","x?e7wp/pAwWsGtHMmZFN","k)=^ZNXT5}xeyBm%]ucU","B]Ed84nHeBfujw$eHsG1","#tiO:D&4yBB7VO}}f(0d",",3X5<?A'KdZA=L<o}z^c","v?8[}=__ZdrO/=9[*o}2","#;1'E&Q*}~Fx@Ti}bR_K","gGx18e^m&<w;yqYW^JGk","CZ;AV1oMBpfj6vH6CRA1","_HfOvM_^ah'uHqUp_=F#","{h\\&&I~\\b{$tim2{CnG\\","\\?HTrk4Tv'QukYQU8f(/","%$m)V;]:MA[vq:<:QmO6","6#5Nd_t$5Y"])) (d 74 (a9 (n75 ["4?wF;us<N[43dfTc7auy","h@7<~[7xI(+Q+:8r~ny(","Ul2?YQAPPFjL4P1ZvvC8","DYjm+LR7t)f2fx@(1Bz#","vJ]_{c)sWfw,n;6AHt\\:","S8Rw|w@:C\\<cEHW%kfD)","~IQ=6H+rTe#bp$dvf>cz","xANbs;YvQ*I%rnW0=0da","asd3qd<_;LN.?bRjJ:pE","nIzkoW^&<]\\RmyzKa.`&","R@~B{NbG?ds=):+]BptF","NocZiL=ag&ab6j7SAC;?","&)#tI0Ej)e^&TaWU4B<`","[)X#(ihN89:(^5W@iz\\b","M^dB]\\\\zPA85yQ)WGPUC","7YHmhu=)5^IxqJzn>,BI","iQ3EG]b}Wd6L[p^)`C:3","A[`YmJfu<&QgHji8@C8X","472/ZK%Bk~<o_.vC{ag(","U$Cp*C|.e**sef#1]"])) (a9 (n75 ["&U5%Ar@Y;wd`UvvtpYh2","o,\\LE$EC:DC}7q;&Z\\f*",")vb4(J0['K.qU*`fFt1r","toqWo>|K<Y]A?+_$/BUe","*GAU|Ja2g,_SA7U4.O+P","|$;EinirBHDz?1NHtP5T","Vjkn4qKi9T/.O@z49dm,","@Z1S1=j]$1=UJ:+9z>_e","e[ExAgm/a]qwNy)Pr.vE","h$GQ%.)J:EGL1Mt3aUEm","%(n`VJCZL`xdX$yi9Y`o","J22kh~N_hO[9h.Zpvp[D","cIg,H$>Z?%On/#?509UR",")L#Lk/5{rvw(K<Y=#,[s","t;Hy.r{H)db44A]P]Ln=","sr\\%uED[7LQo~#.p>&LF","(fiZ7|%^<T%~Us%VssOh","<K2/2P$WM<,qUujet1R+","a2TX|=j<WAT`2PRhA%e&","%w'g/.sa6mQ6_1v[sPsg","QrZ^zIVVT@#(f9m]QWV`","\\O2|vvGx1'~ScT<r/H}i","#*|6$*h=d<N2UV2Az[%z","D:p[K%^YA{t?[WM.\\/5\\","&0`iOK?XqV;PlE+&/pmC","e~`?l6\\}'h#ZEw1nI#%K","g,FeHFPo1R`Xy|_F'KP{","L|A>$qKbRESc5B0+m7Z:","/u^~mMK}=>eqDI+:iZE7","K0ce2eT6sbps.Ivie@;>","T0$IV|1KnTrp&}Q4EwJC","oi2N]j8keSc7qX)Nq[(+","=+4T_*4G\\wnjYbSA3~X>","O)$=M+yPiQTv)3DtUZ6h","@~eIUFHh}Ym#`VL{P@SV","[d6s>jQmuJ5dz%3Jv#_E","iQ6ej>:}H3Wg2=+Hi+(j","g_6k"]))))))))))) (a9 (n75 ["%llbxL;>0gOXxBk:LP","moV0qmc0P^4r_Kmu#s","ME}F8`S,H?q^~*2(+p","e.rb;onVDO|lLl&yU{","Syz[,Lbv5>sm8kQHPv","N|}`8x1z'2sp*>m"]))))))
  ⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨r9,⟨r10,r11⟩⟩⟩⟩,⟨⟨⟨r12,⟨r13,r14⟩⟩,⟨aw,⟨r16,bG⟩⟩⟩,⟨⟨r18,⟨bu,r20⟩⟩,⟨r21,⟨bA,r23⟩⟩⟩⟩⟩,⟨⟨⟨⟨r24,⟨r25,r26⟩⟩,⟨r27,⟨r28,r29⟩⟩⟩,⟨⟨bT,⟨r31,bL⟩⟩,⟨r33,⟨bV,r35⟩⟩⟩⟩,⟨⟨⟨bU,⟨bM,bO⟩⟩,⟨bt,⟨r40,r41⟩⟩⟩,⟨⟨bQ,⟨r43,r44⟩⟩,⟨⟨bH,bD⟩,⟨r47,r48⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bE,⟨r50,r51⟩⟩,⟨r52,⟨bF,r54⟩⟩⟩,⟨⟨r55,⟨aA,r57⟩⟩,⟨bx,⟨r59,bK⟩⟩⟩⟩,⟨⟨⟨r61,⟨bX,r63⟩⟩,⟨bC,⟨r65,r66⟩⟩⟩,⟨⟨bN,⟨r68,r69⟩⟩,⟨r70,⟨r71,aB⟩⟩⟩⟩⟩,⟨⟨⟨⟨bW,⟨r74,r75⟩⟩,⟨r76,⟨r77,r78⟩⟩⟩,⟨⟨bo,⟨r80,bJ⟩⟩,⟨r82,⟨r83,bP⟩⟩⟩⟩,⟨⟨⟨bI,⟨r86,r87⟩⟩,⟨bS,⟨r89,r90⟩⟩⟩,⟨⟨bB,⟨r92,r93⟩⟩,⟨⟨r94,r95⟩,⟨bq,r97⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def ab:=tree85 d (fun i=>[JAZ,JAY,aq,al,aC,aD,aF,aG,aH,aI,aJ,aK,aL,aM,aN,aO,aP,aQ,aR,aS,aT,aU,aV,aW,aX,aY,aZ,a_,b7].getD i JAZ) (fun i=>[(uFK),(uA),(uCM),(uBJ),((fun t=>jU (t%268435456) (t >>> 28))),(uZO),(uL),(uP7),(uFy),(uSN),(uZU),(uHh),(uFc),(uU6),(uBo),(uEH),(uFi),(uJ),(uIq),(uBj),(uSV),(uF),(uG4),(uAV),(uLT),(uNq),(uMH),(uAP),(uUh),(s 4 9 18),(uJg),(uHx),(uB4),(uGm),(uAo),(uDX),(uTB),(uR8),(uJb),(uJo),(uTC),(uOW),(uGG),(uBq),(uEr),(uFV),(uKt),(uA3),(uBQ),(uDz),(uE4),(uJw),(uQu),(uB),(uQ4),(uAD),(uBK),(uAn),(uAU),(uM),(uG),(uPt),(uLK),(uDu),(uJj),(uQT),(uSw),(uZz),(uNg),(uSC),(uAN),(uHw),(uBm),(uCi),(uOV),(uCI),(uAX),(uQt),(uBV),(uAS),(uAJ)].getD i (uFK)) (uFK) 7 5 7
theorem qPQ {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:ℤ}
 (r0:0<=x22)
 (r1:x_z x22 x21 x28)
 (r2:xce x21 x10)
 (r3:x92 x21 x10)
 (r4:0<=x23)
 (r5:xK9 x23 x28 x10 x8)
 (r6:bZx x23 x28 x10 x8)
 (r7:xce x23 x12)
 (r8:0<=x24)
 (r9:Jal x24 x28 x10 x19)
 (r10:J95 x24 x28 x10 x19)
 (r11:xce x24 x13)
 (r12:x85 x25 x17)
 (r13:xgy x25 x17 x18)
 (r14:xcJ x18 x31 x14)
 (aw:Jd5 x3 x4 x15)
 (r16:J8X x18 x16)
 (bF:xb9 x8 x11)
 (r18:0<=x8)
 (bt:0<=1+x19)
 (r20:xAz x8 x19 x26 x29)
 (r21:x9j x28 x26 x17)
 (bx:x92 x21 x28)
 (r23:J6c x20 x22)
 (r24:xAC x29)
 (r25:0<=x0)
 (r26:xvq x26 x9 x0)
 (r27:x9j x2 x9 x18)
 (r28:J6y x28 x21 x10 x8 x3)
 (r29:(0<=x28+(-1)*x21+(-1)*x10\/0<=1+(-1)*x28+x21+x8+2*x3))
 (bS:xvw x26 x17 x8 x3 x12 x2)
 (r31:0<=x17)
 (bK:0<=x18)
 (r33:J6A x17 x21 x8 x2)
 (bU:0<=x30)
 (r35:x_v x6 x26 x17 x20 x8 x3)
 (bT:x_u x6 x26 x17 x20 x8 x3)
 (bL:xKI x5 x26 x17 x4 x8 x3)
 (bN:x_y x5 x26 x17 x4 x8 x3)
 (bq:xKF x7 x26 x17 x30 x8 x3)
 (r40:xgy x5 x7 x6)
 (r41:xgy x6 x5 x7)
 (bP:J9Y x18 x31)
 (r43:xAB x18 x31)
 (r44:0<=1+(-1)*x17+x3+x13+x1)
 (bG:J7f x9 x25 x1)
 (bC:x9j x18 x31 x14)
 (r47:0<=(-1)*x3+x4+32*x15)
 (r48:J8M x16 x27)
 (bD:0<= -3+x20+x9+(-1)*x26+(-2)*x11+(-1)*x1+(-5)*x27)
 (r50:bZV x16)
 (r51:bZV x11)
 (r52:bZV x10)
 (bE:bZV x1)
 (r54:bZV x4)
 (r55:bZa x6)
 (aA:xnU x13)
 (r57:JeF x23 x12)
 (bu:bZa x5)
 (r59:J5K x3)
 (bJ:x_x x6)
 (r61:J4P x23)
 (bW:xnU x7)
 (r63:J5C x24 x13)
 (bB:bZa x14)
 (r65:x_x x12)
 (r66:bZV x15)
 (bM:Jfn x3 x6 x8 x11 x16 x17 x20 x25 x26 x27)
 (r68:bZa x13)
 (r69:x_x x10)
 (r70:bZa x15)
 (r71:bZa x12)
 (aB:J55 x14)
 (bV:bZV x19)
 (r74:x_x x11)
 (r75:(0<= -47+(-1)*x4\/0<=46+x4))
 (r76:JcW x20)
 (r77:J9P x18 x16)
 (r78:J5P x27)
 (bo:xnU x16)
 (r80:(0<=74+(-1)*x20\/0<= -75+x20))
 (bI:Jb0 x10)
 (r82:xnU x15)
 (r83:J99 x10)
 (bO:J4P x11)
 (bH:JdN x24 x13)
 (r86:J5C x21 x10)
 (r87:J4P x18)
 (bQ:bZV x13)
 (r89:bZa x16)
 (r90:J4P x12)
 (bA:J5C x23 x12)
 (r92:J4P x14)
 (r93:J5P x12)
 (r94:xnU x11)
 (r95:xnU x14)
 : False:=by
 exact Gap74.uci (jYT x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  (efAi Jhs (l yCc) ywF ywG Jh8 ywH (l yCd) ywI Ji2 (l (q yWw)) (l (o Ji0 (q yWx))) yCf yCg (l yCh) ywJ ywK (l JYQ) JkS Jgw JYW ywL ywM ywN (l (q (a yCs jVO))) JYT JgS JPZ ywP (l (o JYU (q yWy))) (l (o JYU (q yWz))) ywQ Jhc Jh3 yKQ JkT ywR ywS ywT ywU ywW JlD JlZ (l ywX) (l ywY) (l (q yWA)) ywZ yx0 yx1 yx2 (l yWB) Jl5 JhY JRj JPW yC4 (l yKX) Js4 (l (o (q (a JoD Jck)) (q (a Jrj JfX)))) (l (o (q jVE) (q JiU))) (l yKY) (l yWC) (l yUm) (l yCu) (l yWD) Jlq Js3 Jkl (l yWE) JhL JRz Jkf Ji1 JRr JsK (l yWF) (l (o (q (a (k (-47)) jVY)) (q (a (k 46) (v 4))))) (l (o (q (a (k 69) jVl)) (q (a (k (-70)) jVS)))) (l yx3) (l (o (q yBH) (q (a JgY jVX)))) Jnw (l (o (q (a (k 74) jVl)) (q (a (k (-75)) jVS)))) (l (o (q (a (k 23) jVD)) (q (a Jno jVB)))) Jnx (l yWv) (l (o (q yx5) (q yx6))) (l (o (q (a JQ1 Jg6)) (q (a yx7 Jga)))) (l yWi) (l yWG) JjK JjR (l yCv) (l yWH) JYN (l yK4) JRb Jpb)
  (d 50 (uFK 0x912f30) (d 13 (d 51 (uA 0xa04051) (d 1 (ab (n75 ["%w9\\(\\6J'0MXFc_7XL/","&<C^6:NE^5tQF[V2>}1","KY`fT=:,@XOS8Jw13fO","0Pf/dZn4^qR8rpl.K=3","e8*z~y;lu8T2fT0dNgj","V((9QvIMR~gScsWq^Hg","NsCd=Ji@<yK.XoVC&mO","&&4G;}'^FzncB.2tHYH","?mY(*?6<`YJ7eiPa<6'","Ir<&s\\MAb3%KAmUSZlH","p5:'g_#w1AhsM}n4M2J","^VL|c>RgA7+BP@Ixk+q","04<<{rgOByrnKuSV<S>","sW@Z|~e#\\+zxcza(O@L","^ULosf4)/H%qr'QVx:0","fI#2hUeyWe1E6i(`qx*","[EYLe.FH=gqF8ZURa6Y","*|J@Y0z}|h8F9CkP;CQ"])) (d 67 JAY (d 33 (d 28 aq (d 62 (uZU 0x1735743b92f1f2870d148301ad3177e1) (d 41 (d 29 al (d 59 (d 63 (ab (n75 ["((s*e&<VI.~_c[~ycz35","C21y38C<X1z=@96Xc)5#","U6cBL:ZY'f9#XB6'Dzc3","MIwuVd~sV[*h7$*>PAn`","d{um;YB]ohpE6xSP[XI*","DJo\\N9>$(NJT~<ZO:LXe","t9`ad,qn9H6ktc+aa_U0","xx0>IQ2s<^)/PhFBi&:p","CHjsG`8g2wL,OrvMULHx","JisF56vP&x<X0SVt+3P+","Xx7ew^Pg]NKn#]T&U1=z","HCg*#?G=YwT>kZNm#V_i","rg?HXfk.EQHkLDp8=++w",".&TED[P$Zc]POy>Rxg`M","{X?.}RvSxzUXWX>%}3Tt","(4ioRuUGO@H;.Ujgp\\=,","NHMM1*c9=M@zFT&`S*ku","HWXRR9j~1fspbI.7*fih","k~2o33qs8BN|$c|<iLVv","Gd<GI'/x'9{^R9xY{;*p","(Uqf^e*@*l/H^pR6ISH8",">Ra/w3zs[42_RIIlAvhR","BZVFLvNfx#TVb{d,w${T","L`,8Le'kFbc^fCT?+u9.","}jp:v?n#9z>kS`N(Qbyd","|S(6@eL5)<IJ2+u|;WH6","\\MM3E*1SMQ^iv5@>JuvS","#@,,_*:gtMq,Y8m=hT\\+","<</_ZHE;Pe6u_bBgiXA%","Cw2*tMU'BP7daoTQg6Y1","fH{xV8<P7:K_xoji_i~,","IIPbFE=5\\gR\\:H]uhDyf","3NUI6.\\OrJ+5v{*0sm/8",":\\=dwCVq'gtXB_wZ1;/9","~d5taTNw'S@(m2Q)^a\\Q","(H]S(_V4R\\;$EoK{`;?%","#4ny3QR0^/oM%`evpGUW","7L'Nj'nx}s7jV(8fm:mI","$w}3Fj()nC8Zr1zEH]G*","~d9|%`;W+l_N"])) (ab (n75 ["+Wq]Wlh~LF9bX}IpH*29","bys/{GB[5~J928gf=_Ib","byJbD`hv0>Ii.@ENT7'V","K~0XYq?rFe~7e'/oRtcl","GlswHx8#<O4{AW?XAh6I",".[F_jw8zf%fO;uQ1gan;","jq8L@C5s6^tT?'t([Q3]","]3I}\\Zu?5\\m4{Ba&bn|Z","b*(BvjAU0@'t$Ac$|1b`","+7E[,MA|%V9:R=s2CBE#","F@|0DnI0XF>G=TF\\yOOz","r_R)_$qz{=Uz`J~2o1~K","e`d7VH6FxiX^EiBr'A+D","po:||QN%%.CCX$s>Dq$w","R3A$??Q/#ILc}ZsBaY`Q","1v;'^P;;aZ}QYa^{e%K?","u9Tvf&"]))) (ab (n75 ["[(?(ZZBu:Js0`P's_M^",">rWQO&_(v,S'BT&D)%T","l],f2.89z;$wH4:m(gz","D~xb^s3W?=Hm?4<&guT","Eb9Ac5k\\.o$H7fMD.e>","VB`N[^$vD6>E,R9"])))) (d 29 al (jU 6396432 0x2bf90ee4be62ca0b06654030864eaf81))))) (ab (n75 ["%U_J'Y7V=[&~R$VOSuv~","=$,aHd*XjxQOlCI|BR8e","Ns(Z_vn^o'j~(+yEW{E)","=U/DE{mC|i[>,4ORK+:Z","yI_J&)C16<SfSH\\ow*?V",".EGf^Hzv{06J&)LtQ/;4","3jI21a&b1Gt)P}'a%5)|","/f$~l.6UY~FyG^dga7k:","9}>&v)6,w'7COC']8.Ft","KZdDsu<0mB[]'WjxdZVq","r0Vp#*xg$>:EsK7|C;x{","UpA<6;W,2NpzYBc{B9;h","7s|~;wXv+7oVRkQiVDW1","cHO;iEF(+Vf_0\\v?/P(i","g}$*l3}G(O`l,c7a<loN","4l}Z5*]?/JSDmAQq*WE&","~|xOE8WUydgZ#E&k+%4i","HVJ0hP4{*$2$LbUnDv0}","Qv_~t0\\Kb<N|2_ohBotU","UamkPr1#w/sAylHZfwU^","asmyK\\u6Rx015vb@Z5e5","(i;0r^?|}0V6z+U;=['z","w%1l9]$[Bd<e8F?L\\4{$","=wUB+>GK)4I<lJgy>==a","Y,^[a[32(T?Fuc^H@q*h","<idx'|u;+]L(&n>1Qt_w","bY@c~YH[LlhM=:kb*V+v","mBkBEP}[$iJv,R=K%tc+","&v/*fQDngIeo&u|L@)ab","7?mw^D<`\\=eZrMo(&{i]","BMV8uw'81sT>>7WN2xsd","J.CpnIkMWl*8NuNy7P"])))))) (d 51 (uA 0xa04051) (d 67 JAY (d 1 (uKt 0xdfc9e31f747cf0450009d743) (d 33 (ab (n75 ["$h.6YE]H`PYB@GKu5f9W","n%Tw>1]Tf1j`L7B8L$,^","HnpDg9(=6k=Y2{an1tgg","NXifI%Eg_>h(Mh6'%HP=","cs)&Ccm4oYrjUoY3J|6$","Otb=V49*wnQBm+=eTNOn",")g&</m@eNWv$Y'<V"])) (d 29 (uE4 0x7fe164fa3f7e91f9c2100d0020f0f9d39) (d 41 (d 28 (uE4 0x7fe164fa3f7e9278c2100d0020f0f9d39) (d 70 (jU 8460818 0x1feb7f409e41e35cf0cf25014100010f6f) (d 68 (d 6 (ab (n75 ["&OBJa|=*o.(v;{W2SL8","n7gO,a*}F:Huj^:vcf8","'](8geBDsgvL)+|W[{2","H(i7MXn:R<s<MMf6MhY","VS5(,NH7pYr+_t;GlEx","%G{10?.~rdp=o9ZToz=","t*g5u.0pq`j}+5)B[lB","Sq+btFNdp<~td@TOOkV","qlCBXB42Stq[%3HQpwW","Juk?.jt'AW:(b[5|jq@","(*NDvo8H^N`FEw9j{yR","yxK1yJ7Gk&O\\B`iYRpc","[AqoeZd>=&XP;f&r,1\\","m[}0VWO?`rX_2(F"])) (d 40 (jU 10654363 0xbfebd0d61e1e04f8f7a28e8e8b911e87239400966868b05d204b971f181a0961) (d 79 (ab (n75 ["+h}5*%J?c~2O$r78TI+$","z3)oyH]d}J>VWZCZ|+NX","Gi;m..rdh\\SN__U9U~d?","Q6Y+/f;`OI~jAek9cT`D","~J:|~(r{',4Y/bLc6D[y","t,a_uD+V;<3;0?A9g,fA","T``byPm&6(lwtEy`$8C}","'D8L`P*3z29?$)icUt}q","G+H.r_P;[bku$TFNc\\o\\","Y+C++++D*$V,e(kr*Jp8","|(d+*ypXe'DUsd_`bId5","7.ALdV2NFSnrj9tco>2J","l7m[dBjr4:>B1HShcxMk","(sfX+b?z&,`l\\r{>?5~=","aY@K(Ai_Xzi`|2|(=+e%","t$DGw8(Em=Lc;SWJT*E)","s?O(>]\\(Jd.mq6o,KNv|","[<jWv<B^D5|?oR=[jvE6","\\I|GTE?8gdWO(Zb0c{/J","0ibb|&:O}b:qca{hoUg.","o:u~s]Cs6vE;<n~.b:=p","Sk%XJjmcJ\\/3Q|m1LC8w","B5At{6MrJW^V=NIc#b8:","gXf0`\\9;@lKewa$*qh5f","^iPWAWN$)Zl2vPh49AJH","cfI|IFtrpwX$*'Bvl]x?","<>_mpCNRy'hc.4A~/|R\\","9b(X3%L.P*XUFR3lOEw.","&s0p&3k>}=dCa<^YaMot","d6|Vp4d32hj;.7HU5v(o","/b_bddKnH/`*7/UE(cMY","P<LOo0b1W@l)/DQm5hcL","sqnm*P,a&=pe|J;HB1?5","3wj){hFr/>ARy3^7p,@8","`Cv5S#@R](qMZ~fx|)/y","F<J/;O7#{=tX0(6tkttq","~UBa8>(TIr&gK>U01b)X","vQu9b0#9TmudtE%YB2sV","Ju+>:9s'~dcd<@,I6yYJ","RJ+l;mp=|\\g+?Rs]?\\7N","7Ft\\"])) (ab (n75 ["&&}p0ZJYMFpg5acX([:","sZXw$Xqp{w}TJO$I}Q}","YoZV`R#H4&^Jo|IQSQj","on~nb`q7,[WeL3y/{Lb","8WUhoG/]MUnWnP=zSn+",">r$(wK;F[khJNPJw{~*","%=Oh5g7?UBoQ/wzt1^G","c<%fM{vq&B\\j1x3]Cu'","V1<`ivcYH1_D7?_t89A","%ZApmjH/Pt$#[*cM=F/","hY/LyLt,(MJ+jHS8:{Z","|D)NFoC,s#6|s'5EzQF","yibf9BNysh1f^^Q;hcb","8MRaktm=ypmVK2O)u"]))))) (ab (n75 ["4/{3]\\@2xxHaM+1C>>k[","'qvEeoURs*hiV}^\\_7'w","b14~'k*329y=L{ht.27I","fnv$gI|0Pl0[Ek(`LwB]","r[G@2sakXQ9SE+s2V^OE","ltk<HYM~,F9[glhSlbwL","cfyQnQ(QomwGwsB\\(H}m","eo;].J1u4h'sP#H@m\\cS","ZZaFP'{3MSygJG)gjr/M","%2@b:;lE_9Qt:e{4[Uh#","~4AhiplG37<*t;YXBTE9","n=1Z7|u@GGS8:aIhp<R:","Yw3aDgZJ?Z`F?>[M~*jZ","=)V]@c8a=fpmy,TRd+ME",">M*hr79Og<*ju8UNysOd","aZ`Ltdlo7p[sS%fgya>Y","bhzQ@%|]`/nzq*}5Igp[","Cj?e/C)/Ee1i^z`YWG/i","Vk2/@|r8lQIl';B`w:iR","y=lbXpBp/[1me@Yh8]KZ","DPI~8x&D`$tMF.x*_wNH","old>mi1uGOaJ,h:eEc+b","Lw8cM*M/{+<nIL8>'lu#","rP=pPW_O2)Y%&zRpz(bg",">|MWC/e\\e_"]))))) (uAJ 0x3bf227d1f6f9eb9e08f65820844941143fb7)))))))))
  ⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨r9,⟨r10,r11⟩⟩⟩⟩,⟨⟨⟨r12,⟨r13,r14⟩⟩,⟨aw,⟨r16,bF⟩⟩⟩,⟨⟨r18,⟨bt,r20⟩⟩,⟨r21,⟨bx,r23⟩⟩⟩⟩⟩,⟨⟨⟨⟨r24,⟨r25,r26⟩⟩,⟨r27,⟨r28,r29⟩⟩⟩,⟨⟨bS,⟨r31,bK⟩⟩,⟨r33,⟨bU,r35⟩⟩⟩⟩,⟨⟨⟨bT,⟨bL,bN⟩⟩,⟨bq,⟨r40,r41⟩⟩⟩,⟨⟨bP,⟨r43,r44⟩⟩,⟨bG,⟨bC,r47⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r48,⟨bD,r50⟩⟩,⟨r51,⟨r52,bE⟩⟩⟩,⟨⟨r54,⟨r55,aA⟩⟩,⟨r57,⟨bu,r59⟩⟩⟩⟩,⟨⟨⟨bJ,⟨r61,bW⟩⟩,⟨r63,⟨bB,r65⟩⟩⟩,⟨⟨r66,⟨bM,r68⟩⟩,⟨r69,⟨r70,r71⟩⟩⟩⟩⟩,⟨⟨⟨⟨aB,⟨bV,r74⟩⟩,⟨r75,⟨r76,r77⟩⟩⟩,⟨⟨r78,⟨bo,r80⟩⟩,⟨bI,⟨r82,r83⟩⟩⟩⟩,⟨⟨⟨bO,⟨bH,r86⟩⟩,⟨r87,⟨bQ,r89⟩⟩⟩,⟨⟨r90,⟨bA,r92⟩⟩,⟨r93,⟨r94,r95⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def a7:=tree85 d (fun i=>[aj,av,b9,ba,be,bf,bj,JBA,JBB,JBC,am,JBD,JBE,JBF,JBG,JBH,JBI,JBL,JBM,JBN,JBO,JBP,JBQ,JBR,ao,JBS,JBJ,JBK,JBT,JBU,JBV,JBW,JBX,JBY,JBZ,bl,ap,ak,bm].getD i aj) (fun i=>[(uFK),(uA),((fun t=>jU (t%268435456) (t >>> 28))),(uPz),(uP4),(uZU),(uSK),(uG1),(uCT),(uFi),(uOJ),(uGm),(uA3),(uBQ),(uDz),(uGG),(uJ),(uHG),(uM),(uTB),(uAP),(uaV),(uOh),(uWk),(uFV),(uE4),(uAm),(uQk),(uQ3),(uC4),(uLR),(uBr),(uDY),(uDm),(uAX),(uMj),(uTW),(uO2),(uaL),(uLF),(uH5),(uB),(uB4),(uEb),(uAw),(uOV),(uAS),(uaO),(uAD),(uAo),(uAL),(uS),(uI),(uKf),(uWL),(uSw),(uBj),(uZy),(uQm),(uHq),(uG4),(uav),(uD3),(uVo),(uII),(uau),(uLH),(uZu),(uE8),(uG),(uCj),(uR9),(uHs),(uGk),(uYe),(uNs),(uSE),(uHI),(uLT),(uAJ)].getD i (uFK)) (uFK) 7 6 7
theorem qPR {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:ℤ}
 (r0:0<=x22)
 (r1:J4C x22 x21 x28)
 (r2:x_z x22 x21 x28)
 (r3:xce x21 x10)
 (r4:x92 x21 x10)
 (r5:0<=x23)
 (r6:xK9 x23 x28 x10 x8)
 (r7:bZx x23 x28 x10 x8)
 (r8:xce x23 x12)
 (r9:x92 x23 x12)
 (r10:Jal x24 x28 x10 x19)
 (r11:J95 x24 x28 x10 x19)
 (r12:xce x24 x13)
 (r13:x85 x25 x17)
 (r14:xgy x25 x17 x18)
 (bG:xcJ x18 x31 x14)
 (r16:Jd5 x3 x4 x15)
 (bW:J8X x18 x16)
 (r18:xb9 x8 x11)
 (bM:0<=x8)
 (r20:0<=1+x19)
 (r21:xAz x8 x19 x26 x29)
 (bO:xcJ x28 x26 x17)
 (r23:x9j x28 x26 x17)
 (r24:x92 x21 x28)
 (r25:J6c x20 x22)
 (r26:xAC x29)
 (r27:0<=x0)
 (r28:xvq x26 x9 x0)
 (r29:xK7 x26 x9 x0)
 (cs:x9j x2 x9 x18)
 (r31:J6y x28 x21 x10 x8 x3)
 (c9:(0<=x28+(-1)*x21+(-1)*x10\/0<=1+(-1)*x28+x21+x8+2*x3))
 (r33:xvw x26 x17 x8 x3 x12 x2)
 (cw:0<=x17)
 (r35:0<=x18)
 (cv:J6A x17 x21 x8 x2)
 (cg:0<=x30)
 (ci:x_v x6 x26 x17 x20 x8 x3)
 (bL:x_u x6 x26 x17 x20 x8 x3)
 (r40:xKI x5 x26 x17 x4 x8 x3)
 (r41:x_y x5 x26 x17 x4 x8 x3)
 (cm:xKF x7 x26 x17 x30 x8 x3)
 (r43:xgy x5 x7 x6)
 (r44:xgy x6 x5 x7)
 (bX:J9Y x18 x31)
 (bT:xAB x18 x31)
 (r47:0<=1+(-1)*x17+x3+x13+x1)
 (r48:J7f x9 x25 x1)
 (bU:x9j x18 x31 x14)
 (r50:0<=(-1)*x3+x4+32*x15)
 (r51:J8M x16 x27)
 (r52:0<= -3+x20+x9+(-1)*x26+(-2)*x11+(-1)*x1+(-5)*x27)
 (bV:bZV x16)
 (r54:bZV x11)
 (r55:bZV x10)
 (bH:J5C x23 x12)
 (r57:bZa x12)
 (bN:bZV x4)
 (r59:bZV x1)
 (b_:bZa x6)
 (r61:xnU x13)
 (cy:bZa x5)
 (r63:J5K x3)
 (bS:x_x x6)
 (r65:J4P x23)
 (r66:xnU x7)
 (ch:x_x x12)
 (r68:x_x x0)
 (r69:J71 x3)
 (r70:Jfn x3 x6 x8 x11 x16 x17 x20 x25 x26 x27)
 (r71:xnU x10)
 (bI:J5K x13)
 (cx:(0<=(-1)*x18+4*x16\/0<= -1+x18+(-4)*x16))
 (r74:bZa x15)
 (r75:bZV x13)
 (r76:J6v x18)
 (r77:(0<= -43+(-1)*x29\/0<=42+x29))
 (r78:J55 x14)
 (bJ:xnU x15)
 (r80:xnU x16)
 (bZ:J55 x11)
 (r82:J8h x1)
 (r83:J5C x24 x13)
 (cj:J4P x26)
 (bY:J7d x13)
 (r86:J4P x14)
 (r87:J9P x18 x16)
 (cq:J8h x10)
 (r89:J6T x12)
 (r90:xnU x14)
 (bP:JaG x13)
 (r92:bZa x0)
 (r93:J6w x12)
 (r94:(0<= -33+(-1)*x4\/0<=32+x4))
 (r95:J7A x1)
 (bK:J6u x17)
 (r97:Jef x29)
 (bQ:J8S x2)
 (r99:x_x x14)
 (bA:JaA x3)
 (bx:(0<=17+(-1)*x24+2*x13\/0<= -18+x24+(-2)*x13))
 (bE:J5P x8)
 (aw:J6u x23)
 (bq:JbO x28)
 (bF:J55 x9)
 (bD:J6v x23)
 (aB:J8i x7)
 (bo:J55 x12)
 (bC:J6T x17)
 (bt:x_x x8)
 (bB:J7A x2)
 (aA:xnU x11)
 (bu:bZa x16)
 : False:=by
 exact Gap74.uci (jYT x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  (b 57 (b 28 (b 14 (b 7 (b 3 yWq (b 5 (b 4 ywF ywG) (b 6 Jh8 ywH))) (b 10 yWc (b 12 (b 11 (l (q yWw)) (l (o Ji0 (q yWx)))) (b 13 yCf yCg)))) (b 21 (b 17 (b 15 (l yCh) (b 16 ywJ ywK)) (b 19 (b 18 (l JYQ) JkS) (b 20 Jgw JYW))) (b 24 (b 22 ywL (b 23 yCk ywM)) (b 26 (b 25 ywN (l (q (a yCs jVO)))) (b 27 JYT JgS))))) (b 42 (b 35 (b 31 (b 29 JPZ (b 30 ywO ywP)) (b 33 (b 32 (l (o JYU (q yWy))) (l (o JYU (q yWz)))) (b 34 ywQ Jhc))) (b 38 (b 36 Jh3 (b 37 yKQ JkT)) (b 40 (b 39 ywR ywS) (b 41 ywT ywU)))) (b 49 (b 45 (b 43 ywW (b 44 JlD JlZ)) (b 47 (b 46 (l ywX) (l ywY)) (b 48 (l (q yWA)) ywZ))) (b 53 (b 51 (b 50 yx0 yx1) (b 52 yx2 (l yWB))) (b 55 (b 54 Jl5 JhY) (b 56 JRj (l yWH))))))) (b 85 (b 71 (b 64 (b 60 (b 58 Ji1 (b 59 yC4 JPW)) (b 62 (b 61 (l yKX) Js4) (b 63 (l (o (q jVE) (q JiU))) (l yKY)))) (b 67 (b 65 (l yWC) (b 66 (l yUm) (l yCu))) (b 69 (b 68 Js3 (l VwW)) (b 70 (l yL1) (l yWE))))) (b 78 (b 74 (b 72 JYp (b 73 (l (o (q yB6) (q JRg))) (l yWl))) (b 76 (b 75 Jkf JjK) (b 77 (l (o (q (a JiK jVn)) (q (a JiL jVZ)))) (l (o (q (a JYH jVw)) (q (a (k 42) jVd))))))) (b 81 (b 79 JRr (b 80 Jnx Jnw)) (b 83 (b 82 (l (o (q (a (k 5) jVJ)) (q (a Jh4 jVG)))) (l (o (q (a Jii jVe)) (q (a JjZ (v 1)))))) (b 84 (l yWD) (l (o (q JRA) (q yL2)))))))) (b 99 (b 92 (b 88 (b 86 (l yKc) (b 87 JYN (l yx3))) (b 90 (b 89 yKT (l yw6)) (b 91 Jpb (l (o (q (a JhC jVk)) (q (a (k 6) jVL))))))) (b 95 (b 93 JjX (b 94 (l JYF) (l (o (q (a JnY jVY)) (q (a (k 32) (v 4))))))) (b 97 (b 96 (l yWI) (l yVi)) (b 98 (l (o (q (a Jkh jVw)) (q (a (k 17) jVd)))) (l (o (q (a JjG jVH)) (q (a Jkg (v 2))))))))) (b 106 (b 102 (b 100 JYM (b 101 (l (o (q (a JgO jVP)) (q (a (k 4) (v 3))))) (l (o (q (a (a (k 17) jVp) Jg6)) (q (a (a Jkh jVf) Jga)))))) (b 104 (b 103 (l yWJ) (l yWK)) (b 105 (l (o (q (a (k 35) jVz)) (q (a JPT jVu)))) (l (o (q (a (k 5) jVC)) (q (a Jh4 (v 9)))))))) (b 110 (b 108 (b 107 (l yWL) (l (o (q (a JiM jVF)) (q (a JjH (v 7)))))) (b 109 (l yBy) (l yUs))) (b 112 (b 111 (l yWM) (l (o (q (a Jih jVH)) (q (a Jj0 (v 2)))))) (b 113 JRb JjR)))))))
  (d 53 (uFK 0x913131) (d 36 (d 44 (d 14 (d 54 aj (d 2 (a7 (n75 ["gDp<rvQoYpm1:y=;t6`>","RuTV2HnT]@y8|HOvu#|%","{DJ8XQ%Q15^SA~`b.psK","8bkdJ~~(4;N1QC|`6Ag&","o@p*qb[wdSj8%aJVezUW","RxsAgIQF/jIS8Y4_r\\up","3%9bu[]TPN1L3nab=\\YP","n$ck|`3:oq<k1<+aK#{1","[1^J`b${k1o:0h'Hzk3o","*G(]Cm,|>9M*[zT7:<v%","+r>O`vhk$SG`1B[]?;A+","M?`5{)Qr;%1kHs,=Ssm&",".z~\\)b*wJ%fJ"])) (a7 (n75 ["'YJ7rXZUyv=fUS@Jp88I",";^1e/c4kttgJ\\r[y$tZ(","x|MP6ptYPs^m8\\mjKN;=","}ks])f8tyABW.~U7B8dZ","1''>${zEcao03pf]v<;M","svy8yAMK*VxIVGL)CHQo","uy.d>IQ#V%&M*z2~#u}@","6*QR[~Jq65xJX;o8A=}H","vU(?KzY<_nx:TgsZ*o<h","QlG[:L.k1>#C;9<U>@GI","iY\\O|A~X@Aa,HH3ut4Q\\","|*XNO0y:1EmilhYHPW,\\","Obzz$4?0#4R6NFjIx5K_","Gcf\\C1>B,4BdWdgGTc4;","OoAtM,ecSS@@TUAPU)'(","Iq.FJ)%btj?es`,$V9@9","3yc%7Xp5<#^#8)`m\\=y+","vaHP@7ew/\\~0sMX~(2<q","_=]3}DW6JEeskOY`j\\{I","2CkK\\,1%4f'[FlM;Al4A","Lyl\\n{$P=J]MkiJ'<itN","Y\\6ZUB,G}M|{4AkTnBUy","J#"])))) (a7 (n75 ["\\wI'PUmy/VEe[1Y7yF","{pb\\vDlS92r@W^,cAD","/('){i7KPP3U;m^jC>","lIMR7];bbGn2rKwTD_","h`MR.?Z7A`xHOfa[@I","@s+JJWJ(lLC=[5"]))) (a7 (n75 ["@+6'Ug{\\Rn{bx6\\u0$","ZDqf1sg*DRQT6jj)U6","(jp.*^ts>?Dm*5+)A7","@m%G|#aX^^~'pz8MW6","U6F/gnEW)7kjFge<jm","mJfs'Yg/B/BW$4$K"]))) (d 70 am (d 54 aj (d 2 (d 14 ao JBR) (d 14 (a7 (n75 ["@^cw&AHVq>IQyD<rb#&D","gE0U4Z$,]RVvkzrCKCoG","uK|;MEY5[~>V]'3q`C6)","(5_xAPQ`]${_u.h~S+s)","~gy#g/R]<$1?6RyU0}@+","&1N(_,Qd:^CV(vgqwU+(","itPIm[:|kx*HtHg4`Fa6","jP>j=atDed)chbyMRv7$","A|HMvZ~Bgn17tJX2?zjc","mS:X:uO{Jw#6Gr:3'a04","1K[#TL7EJ0?s0&n2nS}~","XFQ?i]bq85Z<uKR$0Adw","t@q$E^Vy_B)[lR}%VP,'","#)f%UXI(&okK<MRsV(=U","[:haTp7qF67CMF{fD1BW","^g6r>9mLMlR1Zq8$T:<s","~GNlKVfY9_/(s7y.8@3@",",NHtxb_15(JB(c}}%6um","uA27oDYRJtQP@<3Q4hWg","Tm<Ir%e$xvQfE]CIvZe2","R]EC])8S6#)Wov?E^T1y","';Dxfkn&v<w/={.;r;Fe","IW`{3\\Z_V*%WsCd=Tb)*","nv'*1[<5[#(AAY=Vf(8/","[Jrqc28'eAp>]\\mrcAp;","/+,f(1SKV'Q+TBrjB8n3","a&&l'hf1Q<"])) (d 44 (d 31 (uE4 0x7fe164fa3f7e9278ca100c78020f0f9d3a) (d 57 (a7 (n75 ["0T^C_GcCtb@9Wd2{'9+t","nVlCK%wa.~`IeaiX<ctC","wFwavI,D4K'yCn;mV[K4","v,(K[4m'ps7fMW0V{aNv","$'~,`V/5&v;,?;B$v8F7","j}{ggtSAh,cLMJW^5D1z","=2^c~6_0xT66}'2$aL,&","G237r,&AI4\\(]N1yO8l1","=,d{eIGep&77boc#t[m&","Q*OZe~&L(gXuvcP5]Dh?","S(3=JC6vq5dR|#A);@KL","Bi]h;k5$(`Q|?@_MR^Hu","Z]v][q5UA0ss$4K$mdJm","=mJL};&i%Tgu~c_B0B9U","oELmi<_VBia(aU)WF#sW","jGwvZ<Mc'5N~Et{_6{~%","s``>uCI$q3?L*9ps+ej~","pbxTCi={=gXaH~EA3H}&","0FNJa`gEhX6Rm*7W}~)`","cruy|4v=GRk|"])) (d 7 av (d 66 (uAX 0x38fe8fae27d1f8fa67824d864821065941004f9761a25a) (d 74 (uMj 0x3fcfacdaa0ee85c65d8f62176992082014482093e09361a242) (d 43 (uTW 0xdfc7d50c6745736715150d2e350b475f2f0f04064204042a0298d3517181a0932) (d 81 (d 67 (a7 (n75 ["qCY}]_[v%0J%c9uVUL2P","g&ZS79>1`KDro>D4Ty,\\","N594$(*x;cF?jvQjb(|c","II*N(F*Sk',n)ARZKjN*","smO7AR5x9{:1BF]=7]A2","#=%}KFxXmi9ZCrz15L;;","/F?g<WE#:JQ;5E*j}:Xu","PfvC0AHze5`}H<v0#>^L","L~$vGKlRf/4A,It.U@UA","X@78XlsOX|`0:b^z'@v{","}F@PN|:A+EJd^Y2W4+GC","v4(1ZQcLMX/aW~mJHmeJ","m{27t'=H'5cia&CkYUNk",";#pj7N+BmjkoKH0@\\IKi","_J'^i]xYs5.`G4|];8)e","=@cTMW}lbZ*6<TkndPa$","MQ1oM@BQ`@^]0BKZ3+e)","}MqPUtlT=GeF8jV?P?`d","?@wnvw.uLTj&V40J^MP8","T,R;%^0/<r)C=NR=i3#)","J#kw,GBM@OA8Mp#`Y#Fm","A<toOi|\\h+&le#.t?HG5","vOEO3\\+}QDmr/R97{I_H",")@G9~[*I$|NycBV%{:iP","lL&7rO<rZZ>hYx$h]IIe","DPg.rjx[$Q<a.~?Im%{\\","I/L1y/6SG[lX)\\*=UGOb","P>)s@$O5%ON{*VBA.'uo","n5R&2)u<Xxz5ya6vPvl4","OB:@;CJ|_|;A2d%YX[~q","@Lud).8y<5%NpHtI5~`p","u%X20ljZ+Lq/({Rui}\\g","tyL.`/a2FDyN8$YrLoZ7","ZCP6`IHZ~we$da]y5ZW}","}6$UW)]nkgc6jHuNo8q:","Nf,EU(K,D3#AfW6Ek|"])) (d 87 (uAS 0x3be6ff3c5f0b3545f7cc99956846d029a29052e962704c8bd791290ea) (d 82 (d 88 (a7 (n75 ["&{zHiE#h.W,ME/thXL]","CJc3C1;JhW]r?\\n57r;","CZ?I;:hx2*?7<o>:N[/","UmU.9\\G,SUOpc,G)WvZ","zNwSXQo&nhnM\\)htv{P",":dVKQU{<N'&ejw%NR|K","hziST*`qBgK;U?"])) (d 90 JBW (d 56 (d 45 JBX (d 91 (uJ 0x81b7e9f7f3cbf29a609c4924c93219327e023013bca) (d 46 (uI 0xab405d4f) (d 86 (d 85 (d 92 (d 93 (d 94 (d 32 (uKf 0x2c91f4bbd5a21862009812544be2) (d 95 (a7 (n75 [")CJ%WO)ax1G}Y{J__?<O","lT/jBxpEsI6ScGK@GM(h","_Hgv,p#w?5eU%*%WAO6A","BsFd=E:+(:z2yHFhj,,^","EP]dbsEI8bV;u33+.HMj",")@)2ZZ|]k[*ZDy}Hmiz)","A8V:IQW0@Ai1a[{/?Ax7","<Su}AXwJF5N8aZ=_WqM^","YdTt?]QvKmt`A>sd}/]O",",']4K#>o.m/\\Ma%Kfi:;","gMls,0|(/dUnm2'OeF14","x1'EuBx]T;n.H.e=Un.6","z`^U:Nb>c%ELDUOJuY9b","RT8x,erUljF]IQ(u5l)9","'XsVfYqT\\i~B9Fv;#XdO","80bh\\k+zFP5=z>=]4(,n","SUzs{:e<6~(tTQ$%\\99F","J7LlFc?fJ:g~@M4I.[%F","#pA&rj?J%/%RW._TckYV","9*[y$M(LvU?Vq<M<j,gZ",";g1UxUes`Ax{CrRz8585","*xT3X4xy>{>+t5V$f5<(","lE>`+,6+]Cx:$#u:Ro:n","uN2}1ufM6Ahz(kXq_T&_","%)t5RDKeFMC=a2.Lhnwf","@8YAumpX$jVx<5%p$0P9","3WRY{=;|[~BklA*b:R=#","79ne^0OOF^AOjQuEn)3V","pmHX%Ace+gxW%L&D:Pr:","@?@o.yePRV(+:Tco2[vV","?0^\\,;YjK\\,FJh0qd:{A","lI8Q:MbHNj/L`w2IQ2^d","+%t6soi=LVq*b*/Ar7(q","Z$rvD&w+;^~`ajG=5_[1","R;M[6h<H{S9}N<Q7|d@V","un}OIrIGM3jR'o;t0/N&","nmz~Eg9m&E8GBB}`U`c8","zmv%W/OKQkye4F#7b>kr","sB8G>1UUDQEe"])) (a7 (n75 ["E|&0r(_1Hye@l@+G7,P5","9F>4|W[xicy:VfOEXJV(","R>KOeh8[onJnZbD,$Bxo","kmF:.6n=nrw&sT89`O7o","\\[GGXR2>f]XEbNtHe>}u","Ph=w'g=w\\A<+(nplnucg","icfND^b6yG05Xy_zo#eR","y,X%f9$&cXG,E,%J}')9","&.vQQ[.oD](]AP7)dCPP","GyMT3]X9J'ou1LZlrIFw","6Kdwlp~Vh,W~`iKx1Hv,","QWK24F]_%~37)NrdQtkX","`Wl'ZsB#QV'k3kis_moV","tnGDHG5WjEbZ_'P'{'M5","4TgYY'B$O>RKx)L6Z|CR","Xd<S#}UQPb{_R7D%*19l","_E<fF>7>y)+{*?PFnG1S","gWdRe?7xX$w%FzYqifFZ","w4u<Y{(IW/J*|L}l^+wV","gA\\T`~m+\\xDO%>wQ>S0q",";gYJ9LPteEY`PulM(Gw_","9&&Va4g,aw^.GVy2[5VG","T~QdN:(b<K(*ZV5r~G3P","RN[nal9pl.gHu~L(_m*e","b=sWr#7>2[udOPa%)@&m","4MEjDQbdM<\\#y.R8URE%","MR+H~kIMI%<rs^Q2|RXT","d2t*yEax;U}3>e+{BEGJ","<x1.'l.[e?7oKxm8T]RR","z,X~n[{DU.V>01TN6>%<","c.Cd2Sn0gCD[<*IG]rhQ",")=WK;n4BDNEc.=6Tp)$|","PbPPZa7\\(<d?~|N\\A}Qq","M;qzpzwqI<IC^$9`kc]D","e&15fd^4MM)Mje]J&qA>","P}>@#xEc1RP[n^S;)U^6","05iS2W5WLJ0&IWjUbTeX","@Q+Qi@/:.q@|SMd2Om}?","8V}aT6ozT$OG2,tCb/wA","Whc)MOoV6W{D<:&jE'r\\","$G0^+6d_L<XMg&07BJaZ","8PXE#[2lSB*`)L_\\%))Z","#%&CqY{y#Y|fXQ10.P$"])))) (jU 7373449 0x10220d7f8981d24103)) (uR9 0x12b2597e977525a2ab9004c092a2e8082)) (d 113 ak ap)) (d 113 ak ap)) (uEb (n75 ["(w|I&kb}5;MW:J","Hy)nu+CY6;RGA;","<#e:`U[W3aJ)n|"])))))) (d 113 (d 45 JBX ak) (jU 8458907 0x9ff61b3eff1e0fb2b44c3f06c9e72a0893408d42000b9000e724736a082e))))) (a7 (n75 [",'rQH#p<sHSIb~@Ax%U|","FF:~I@e{idfh]2+P|$a~","NyJR9bWE:@MXHesI>DR7","2b2[k*(z&Bq(H<=8hdYF","E2]JJgO*xm%0oD}v].W'","g<+3d[PL_:~V@yB'E&xN","G?tEvm}4fezwoGv<ydwR","oMF]xmR{[>:lz_SZgA6Y","R:W4q4'gi'T}2Oo6$]d^","g1\\HDAe@}(`2(eMrA5OO","<|d>JS0Wblm4'Js}_&>_","C^rq?67y,^pAb*eRiD#R","R(#`;Qi.?VpBEobn:;ZA","$4@jL{mG;1DW\\AYZMRlJ","'3IhD2i#uEF`V8B{WAbh","2G\\s*s05Q;JYx2X3)SF.",":4=Ivq<,|Nq|[KlK1aC8","h:mC%Fgy1eY)=Tjo*_#j",">0~K9[^c[gJx?4%@`~QT","w8%YElUzA:f=fHs]z1J)","b9]4R"]))))) (uLT 0xd1b7fc78bf2cbf3e7273355427b7053a29829801b2f2000300778722f97989a49da)))))))) (d 32 (uE4 0x7fe164fa3f7e91f9ca100c78020f0f9d3a) (uAJ 0x3bf227d1f6f9eb9e08f65920844a41143fbb)))))))))
  ⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨bG,r16⟩⟩,⟨⟨bW,r18⟩,⟨bM,r20⟩⟩⟩,⟨⟨r21,⟨bO,r23⟩⟩,⟨⟨r24,r25⟩,⟨r26,r27⟩⟩⟩⟩⟩,⟨⟨⟨⟨r28,⟨r29,cs⟩⟩,⟨⟨r31,c9⟩,⟨r33,cw⟩⟩⟩,⟨⟨r35,⟨cv,cg⟩⟩,⟨⟨ci,bL⟩,⟨r40,r41⟩⟩⟩⟩,⟨⟨⟨cm,⟨r43,r44⟩⟩,⟨⟨bX,bT⟩,⟨r47,r48⟩⟩⟩,⟨⟨⟨bU,r50⟩,⟨r51,r52⟩⟩,⟨⟨bV,r54⟩,⟨r55,bH⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r57,⟨bN,r59⟩⟩,⟨⟨b_,r61⟩,⟨cy,r63⟩⟩⟩,⟨⟨bS,⟨r65,r66⟩⟩,⟨⟨ch,r68⟩,⟨r69,r70⟩⟩⟩⟩,⟨⟨⟨r71,⟨bI,cx⟩⟩,⟨⟨r74,r75⟩,⟨r76,r77⟩⟩⟩,⟨⟨r78,⟨bJ,r80⟩⟩,⟨⟨bZ,r82⟩,⟨r83,cj⟩⟩⟩⟩⟩,⟨⟨⟨⟨bY,⟨r86,r87⟩⟩,⟨⟨cq,r89⟩,⟨r90,bP⟩⟩⟩,⟨⟨r92,⟨r93,r94⟩⟩,⟨⟨r95,bK⟩,⟨r97,bQ⟩⟩⟩⟩,⟨⟨⟨r99,⟨bA,bx⟩⟩,⟨⟨bE,aw⟩,⟨bq,bF⟩⟩⟩,⟨⟨⟨bD,aB⟩,⟨bo,bC⟩⟩,⟨⟨bt,bB⟩,⟨aA,bu⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem Kej {zF zH zP zQ zR zT zU zY zZz za zb zd ze zg zg1 zh zi zl zm zo zsec zth zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:J77 za zh zo zy)
 (r8:J5k zth zo zg)
 (r10:J7a zm zth)
 (r12:J84 zl zm zth zi)
 (r14:(zy<=1))
 (bH:(zF>=0))
 (r18:J79 zo zd zF)
 (bG:J5k zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))
 (bJ:J6Z zo zg za zR zth zm zQ)
 (r28:(zg>=0))
 (r29:(zg1>=0))
 (r41:((zg>0)->(((zm+zi)-ze)<=(za+(2*zQ)))))
 (bM:(zyy>=0))
 (bF:J8d zY zo zg zl za zR)
 (bD:J7q zU zo zg zT za zR)
 (r47:J7K zZz zo zg zyy za zR)
 (bE:J7h zU zZz zY)
 (r54:J5z zg1 zzd)
 (bI:JaW zg zi zR zth zm zh zP)
 (r59:JcU zd zg zg1 zP)
 (bK:(((zg1-zzd)%2)=0))
 (bL:(((zR-zT)%32)=0))
 (r89:((zg1-(zg1%4))<=zsec))
 :0<=((((((((0+((-1)*zl))+(1*za))+((-1)*zd))+(1*zo))+((-1)*(za%2)))+(2*zi))+(1*zP))+(5*zsec)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let bx:ℤ:=(max (0) (2*zm-zth))
  let aw:ℤ:=((1+zm)/2)
  let aA:ℤ:=(max (0) (zth-aw-za))
  let bB:ℤ:=((1+aA)/2)
  let aB:ℤ:=(max (0) (zth-aw-zh-0))
  let bC:ℤ:=((1+aB)/2)
  let bt:ℤ:=(min (zg) (zg1))
  let bu:ℤ:=((zg1-zzd)/2)
  let bA:ℤ:=((zR-zT)/32)
  let bq:ℤ:=((zg1)/4)
  let bo:ℤ:=((za)/2)
  refine qPN (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=aw) (x11:=bo) (x12:=bB) (x13:=bC) (x14:=bu) (x15:=bA) (x16:=bq) (x17:=zg) (x18:=zg1) (x19:=zh) (x20:=zl) (x21:=zm) (x22:=bx) (x23:=aA) (x24:=aB) (x25:=bt) (x26:=zo) (x27:=zsec) (x28:=zth) (x29:=zy) (x30:=zyy) (x31:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r10;omega) (by clear*-r12;omega) (by clear*-r14;omega) (by clear*-bH;omega) (by clear*-r18;omega) (by clear*-r18;omega) (by clear*-bG;omega) (by clear*-r20;omega) (by clear*-r20;omega) (by clear*-bJ;omega) (by clear*-r28;omega) (by clear*-r29;omega) (by clear*-r41;omega) (by clear*-bM;omega) (by clear*-bF;omega) (by clear*-bF;omega) (by clear*-bD;omega) (by clear*-bD;omega) (by clear*-r47;omega) (by clear*-bE;omega) (by clear*-bE;omega) (by clear*-r54;omega) (by clear*-r54;omega) (by clear*-bI;omega) (by clear*-r59;omega) (by clear*-bK;omega) (by clear*-bL;omega) (by clear*-r89;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let bx:ℤ:=(max (0) (2*zm-zth))
  let aw:ℤ:=((1+zm)/2)
  let aA:ℤ:=(max (0) (zth-aw-za))
  let bB:ℤ:=((1+aA)/2)
  let aB:ℤ:=(max (0) (zth-aw-zh-0))
  let bC:ℤ:=((1+aB)/2)
  let bt:ℤ:=(min (zg) (zg1))
  let bu:ℤ:=((zg1-zzd)/2)
  let bA:ℤ:=((zR-zT)/32)
  let bq:ℤ:=((zg1)/4)
  let bo:ℤ:=((za)/2)
  refine qPO (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=aw) (x11:=bo) (x12:=bB) (x13:=bC) (x14:=bu) (x15:=bA) (x16:=bq) (x17:=zg) (x18:=zg1) (x19:=zh) (x20:=zl) (x21:=zm) (x22:=bx) (x23:=aA) (x24:=aB) (x25:=bt) (x26:=zo) (x27:=zsec) (x28:=zth) (x29:=zy) (x30:=zyy) (x31:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r10;omega) (by clear*-r12;omega) (by clear*-r14;omega) (by clear*-bH;omega) (by clear*-r18;omega) (by clear*-bG;omega) (by clear*-r20;omega) (by clear*-r20;omega) (by clear*-bJ;omega) (by clear*-r28;omega) (by clear*-r29;omega) (by clear*-r41;omega) (by clear*-bM;omega) (by clear*-bF;omega) (by clear*-bF;omega) (by clear*-bD;omega) (by clear*-bD;omega) (by clear*-r47;omega) (by clear*-bE;omega) (by clear*-bE;omega) (by clear*-r54;omega) (by clear*-r54;omega) (by clear*-bI;omega) (by clear*-r59;omega) (by clear*-bK;omega) (by clear*-bL;omega) (by clear*-r89;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let bx:ℤ:=(max (0) (2*zm-zth))
  let aw:ℤ:=((1+zm)/2)
  let aA:ℤ:=(max (0) (zth-aw-za))
  let bB:ℤ:=((1+aA)/2)
  let aB:ℤ:=(max (0) (zth-aw-zh-0))
  let bC:ℤ:=((1+aB)/2)
  let bt:ℤ:=(min (zg) (zg1))
  let bu:ℤ:=((zg1-zzd)/2)
  let bA:ℤ:=((zR-zT)/32)
  let bq:ℤ:=((zg1)/4)
  let bo:ℤ:=((za)/2)
  refine qPP (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=aw) (x11:=bo) (x12:=bB) (x13:=bC) (x14:=bu) (x15:=bA) (x16:=bq) (x17:=zg) (x18:=zg1) (x19:=zh) (x20:=zl) (x21:=zm) (x22:=bx) (x23:=aA) (x24:=aB) (x25:=bt) (x26:=zo) (x27:=zsec) (x28:=zth) (x29:=zy) (x30:=zyy) (x31:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r10;omega) (by clear*-r12;omega) (by clear*-r14;omega) (by clear*-bH;omega) (by clear*-r18;omega) (by clear*-r18;omega) (by clear*-bG;omega) (by clear*-bG;omega) (by clear*-r20;omega) (by clear*-r20;omega) (by clear*-bJ;omega) (by clear*-r28;omega) (by clear*-r29;omega) (by clear*-r41;omega) (by clear*-bM;omega) (by clear*-bF;omega) (by clear*-bF;omega) (by clear*-bD;omega) (by clear*-bD;omega) (by clear*-r47;omega) (by clear*-r47;omega) (by clear*-bE;omega) (by clear*-bE;omega) (by clear*-r54;omega) (by clear*-r54;omega) (by clear*-bI;omega) (by clear*-r59;omega) (by clear*-bK;omega) (by clear*-bL;omega) (by clear*-r89;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let bx:ℤ:=(max (0) (2*zm-zth))
  let aw:ℤ:=((1+zm)/2)
  let aA:ℤ:=(max (0) (zth-aw-za))
  let bB:ℤ:=((1+aA)/2)
  let aB:ℤ:=(max (0) (zth-aw-zh-1))
  let bC:ℤ:=((1+aB)/2)
  let bt:ℤ:=(min (zg) (zg1))
  let bu:ℤ:=((zg1-zzd)/2)
  let bA:ℤ:=((zR-zT)/32)
  let bq:ℤ:=((zg1)/4)
  let bo:ℤ:=((za)/2)
  refine qPQ (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=aw) (x11:=bo) (x12:=bB) (x13:=bC) (x14:=bu) (x15:=bA) (x16:=bq) (x17:=zg) (x18:=zg1) (x19:=zh) (x20:=zl) (x21:=zm) (x22:=bx) (x23:=aA) (x24:=aB) (x25:=bt) (x26:=zo) (x27:=zsec) (x28:=zth) (x29:=zy) (x30:=zyy) (x31:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r10;omega) (by clear*-r12;omega) (by clear*-r14;omega) (by clear*-bH;omega) (by clear*-r18;omega) (by clear*-bG;omega) (by clear*-r20;omega) (by clear*-r20;omega) (by clear*-bJ;omega) (by clear*-r28;omega) (by clear*-r29;omega) (by clear*-r41;omega) (by clear*-bM;omega) (by clear*-bF;omega) (by clear*-bF;omega) (by clear*-bD;omega) (by clear*-bD;omega) (by clear*-r47;omega) (by clear*-bE;omega) (by clear*-bE;omega) (by clear*-r54;omega) (by clear*-r54;omega) (by clear*-bI;omega) (by clear*-r59;omega) (by clear*-bK;omega) (by clear*-bL;omega) (by clear*-r89;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let bx:ℤ:=(max (0) (2*zm-zth))
  let aw:ℤ:=((1+zm)/2)
  let aA:ℤ:=(max (0) (zth-aw-za))
  let bB:ℤ:=((1+aA)/2)
  let aB:ℤ:=(max (0) (zth-aw-zh-1))
  let bC:ℤ:=((1+aB)/2)
  let bt:ℤ:=(min (zg) (zg1))
  let bu:ℤ:=((zg1-zzd)/2)
  let bA:ℤ:=((zR-zT)/32)
  let bq:ℤ:=((zg1)/4)
  let bo:ℤ:=((za)/2)
  refine qPR (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=aw) (x11:=bo) (x12:=bB) (x13:=bC) (x14:=bu) (x15:=bA) (x16:=bq) (x17:=zg) (x18:=zg1) (x19:=zh) (x20:=zl) (x21:=zm) (x22:=bx) (x23:=aA) (x24:=aB) (x25:=bt) (x26:=zo) (x27:=zsec) (x28:=zth) (x29:=zy) (x30:=zyy) (x31:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r10;omega) (by clear*-r12;omega) (by clear*-r14;omega) (by clear*-bH;omega) (by clear*-r18;omega) (by clear*-r18;omega) (by clear*-bG;omega) (by clear*-r20;omega) (by clear*-r20;omega) (by clear*-bJ;omega) (by clear*-r28;omega) (by clear*-r29;omega) (by clear*-r41;omega) (by clear*-bM;omega) (by clear*-bF;omega) (by clear*-bF;omega) (by clear*-bD;omega) (by clear*-bD;omega) (by clear*-r47;omega) (by clear*-bE;omega) (by clear*-bE;omega) (by clear*-r54;omega) (by clear*-r54;omega) (by clear*-bI;omega) (by clear*-r59;omega) (by clear*-bK;omega) (by clear*-bL;omega) (by clear*-r89;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
end ProximityPrize.SubmissionBinaryLower.uhf

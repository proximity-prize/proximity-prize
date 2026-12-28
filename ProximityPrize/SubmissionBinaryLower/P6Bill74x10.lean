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
private abbrev JA:=(uP 0x594e850aa)
private abbrev JB:=(uDl 0xc65ea96e3e4e8f861214a32f7e18)
private abbrev JC:=(uE 0xa04741404b)
private abbrev JD:=(s 3 7 19 0x591412285025202c51222c5a998080730)
private abbrev JE:=(uFI 0x8d0559024494912500817)
private abbrev JF:=(s 3 8 23 0xc3e1822241112221444b4a1229251830206080a04a4b90)
private abbrev JG:=(jU 4264341 0x5bd3d4e71ae80f1292b74c11798107ac)
private abbrev JH:=(s 3 6 19 0x229914212524902cd2c845740e210)
private abbrev JI:=(s 4 7 7 0x12529a2255610)
private abbrev JJ:=(uAA 0x864d4143202052)
private abbrev JK:=(uIA 0x42cd010808092120511104220a881225b93)
private abbrev JL:=(uY3 0x636dcf23e3d971a2703d70f54ce8489306d86a5c)
private abbrev JM:=(s 4 8 9 0x89432b211010244923)
private abbrev JN:=(uPi 0x1db9dd98a3562265455489fa8)
private abbrev JO:=(jU 5345687 0x75d718bc5ca539885af42f41c140514aece2fb8b8)
private abbrev JP:=(uIA 0x888d0c0404599c4441090308088c231cd20)
private abbrev JQ:=(s 5 9 4 0x8e38c648b)
private abbrev JR:=(uAB 0x854d51416721212d)
private abbrev JS:=(uHS 0x1059a6409d22542854a3)
private abbrev JT:=(uAx 0x438c418141406040443744717620408a70)
private abbrev JU:=(jU 6294037 0x68cefa5f7ae3d7973a78ca7d5d2e14ab905085638dfaae)
private abbrev JV:=(uEs 0x3f3cbd4e16ea1f9747c5214a7187bf0f)
private abbrev JW:=(uR 0x9b514520214041414d)
private abbrev JX:=(uAF 0x4890c4c209191840)
private abbrev JY:=(jU 4236041 0xf8bce96c200129e63)
private abbrev JZ:=(uA0 0x1224210c9241209151243)
private abbrev Ja:=(uB7 0x1494b0548502e)
private abbrev Jb:=(uK 0xad4e4141424a)
private abbrev Jc:=(uW 0x8c35442d20202125492220)
private abbrev Jd:=(uDb 0xe092243010192e4101742850cb)
private abbrev Je:=(uAk 0xc22f35422140292820201711134b)
private abbrev Jf:=(uIU 0x163c5c42541da012014a90b87c3)
private abbrev Jg:=(d 42 (jU 6296083 0x34f5c4d9c4c261db0d5c113244e33939699c105e5db) (d 78 Jb (d 3 (uGA 0xd6fe8d384663846209d0cd1d8046600c444d646394e93a33) (uEt 0x11bf0f059b8588b44d7605981145546e72c93))))
private abbrev Jh:=(uL5 0x393278d044006e44e263)
private abbrev Ji:=(uYN 0x1e13e4042001ca22784c7)
private abbrev Jj:=(uL6 0x137e48b880ae0984118fc8e446)
private theorem bk {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) → False) (r:known c (follow g i true) → False) (h:known c g):False :=
 (choose h i).elim l r
private def bKA:=tree85 d (fun _=>JA) (fun i=>[(uP),(uCb),((fun t=>jU (t%268435456) (t >>> 28))),(uAI),(s 3 7 18),(s 4 6 7),(s 3 6 21),(s 3 8 23),(s 3 10 18),(s 4 7 8),(s 3 9 18),(s 3 8 18),(uKB),(s 4 6 9),(uNk),(uZY),(s 3 6 20),(s 3 7 19),(uJ8),(uP4),(uFx)].getD i (uP)) (uP) 6 1 5
theorem uCnR {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ℤ}
 (r0:bZAz x17 x9)
 (r1:bZIh x18 x17 x23)
 (r2:bZAg x18 x17 x23)
 (r3:bZGw x19 x17)
 (r4:bZGG x19 x17 x7 x14)
 (r5:bZEd x19 x17 x7 x14)
 (r6:bZBf x20 x19)
 (r7:bZCX x20 x7 x19)
 (r8:bZFJ x1 x2 x10)
 (r9:bZDj x3 x11)
 (r10:bZDj x7 x12)
 (r11:bZAf x7 x12)
 (r12:0≤x14)
 (r13:bZE2 x7 x14 x21 x25)
 (r14:bZCB x7 x14 x21 x25)
 (r15:bZAy x23 x21 x13)
 (r16:bZBM x23 x21 x13)
 (r17:0≤x17)
 (r18:bZAz x17 x23)
 (r19:bZE8 x9 x15)
 (r20:bZAt x16 x18)
 (r21:0≤x25)
 (r22:bZDk x25)
 (r23:0≤x27)
 (r24:bZCa x21 x8 x0)
 (r25:bZEv x21 x8 x0)
 (r26:bZAt x22 x20)
 (r27:0≤x13)
 (r28:bZHR x22 x1)
 (r29:bZES x4 x15 x7 x1)
 (r30:bZDu x4 x15 x7 x1)
 (r31:bZCR x5 x21 x13 x16 x7 x1)
 (r32:bZBn x3 x21 x13 x2 x7 x1)
 (r33:bZB3 x3 x21 x13 x2 x7 x1)
 (r34:bZB9 x6 x21 x13 x26 x7 x1)
 (r35:bZFU x6 x21 x13 x26 x7 x1)
 (r36:bZBs x4 x5)
 (r37:bZA2 x4 x5)
 (r38:bZBf x25 x0)
 (r39:bZAt x25 x0)
 (r40:bZBf x26 x27)
 (r41:bZE8 x10 x24)
 (r42:bZAz x3 x11)
 (r43:bZPm x6 x4)
 (r44:0≤-1+(-1)*x15+x8+(-2)*x21+(-1)*x7+2*x12+(-1)*x26+2*x2+(-2)*x24)
 (r45:bZV x1)
 (r46:(0≤-1+(-1)*x7+x12+(-2)*x1∨0≤x7+(-1)*x12+2*x1))
 (r47:(0≤-1+(-1)*x19+x17+(-3)*x1∨0≤x19+(-1)*x17+3*x1))
 (r48:bZD2 x12 x21)
 (r49:(0≤(-1)*x14+x8+x0+x1∨0≤-1+x14+(-1)*x8+(-1)*x0+(-1)*x1))
 (r50:bZBK x12)
 (r51:bZDZ x9 x13)
 (r52:(0≤-1+(-1)*x1+x2+(-1)*x10+x13+x21+(-1)*x7+(-1)*x11∨0≤x1+(-1)*x2+x10+(-1)*x13+(-1)*x21+x7+x11))
 : False := by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
  (ef1 jVQi (l (q (a (a jVZ jVAo) jVU))) (l jVhx) (l jVhy) (l jVhz) (l (o jVh0 (q jVh1))) jVTj (l jVQk) jVZ1 jVZ2 jVTk jVOm jVCJ (l (q jVh2)) jVQl jVQm (l jVrG) jVB2 (l (q (a jVg jVBD))) jVQn jVQo jVBv jVK1 jVCR jVQp (l (q (a (a jVx jVAE) (v 0)))) jVQq jVCA (l (q (a jVFG jVBY))) jVOn jVOo jVQr jVQs (l jVrH) jVQt (l jVrI) jVJQ jVK2 jVZ3 jVL3 jVL4 (l (q (a jVAA jVf))) jVZ4 jVh3 (l (q (a jVrJ jVBN))) jVL5 (l (o (q (a (a jVK3 jVI) jVBs)) (q (a (a (v 7) jVN) jVBR)))) (l (o (q (a (a jVF5 jVT) jVDP)) (q (a (a jVh jVg) jVBF)))) (l jVZ5) (l (o (q (a (a (a jVq (v 8)) (v 0)) (v 1))) (q (a (a (a jVG1 jVA) jVj) jVe)))) jVKx (l (o (q (a jVC jVL)) (q (a jVER jVk)))) (l jVrK))
  (bKA 0x5ad180b3de0a7205d6308f9a12507e019a73282730820b8402010ba381d911020901c201896a0fa9ca00592e3ff8cf1ec467c9ecf9531a66012578dfbc780a2132c158b998821610101168c8e104245cbe43ddc0404e3ae4815939a3cc28f5f2e8c07e30363e30727c26870316030192210114118301c90219034b4056290a00592e2860450101288811422080ca552a0545441147de9583104ad5b4448469408229a25c6910990a20a92803d0f9f49b85ccc7dc63372cd8746dd59c6cc1b7c9e3a77866c173fe32f52b73e6d3e1848529cbef1c02088c90442f9b479a7bf4f3094fc87be46819e04ab1ae14042ee50822aa2a26f300737a1215094d1438450020ce2879d390ad720801a0a6af97048600c246542217292116b0621d5bc4960961cae1c8a658080dc8115dd690700b2f320562c190a4e189cb81c0e89454e1cd90e665a7899180245fa1695522a20887c91c4671448e558c330c4958a80a15cc24eb509820c4d01c9e203c2914809012353aa848240254e86dc23212306dce016a3e01588238200929502830b82a1488d088a91431943198d10914b005c7e629250210a1a309428a4d931a3125012101b9022bbad20e0165f8212596060673b430cf21b938941bc00f93992617263230287e4273479851f7caaaaa303f18e4f15f82888c88482f7021e4e68f30a3e78cc1f228c12e9e0d63cf0d339d02888cc05c2e8181140404a22042220092080ca552ae00c441287a8a15e8938120e41)
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨r16,⟨r17,r18⟩⟩⟩,⟨⟨r19,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,r25⟩⟩⟩⟩⟩,⟨⟨⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨r30,r31⟩⟩⟩,⟨⟨r32,⟨r33,r34⟩⟩,⟨⟨r35,r36⟩,⟨r37,r38⟩⟩⟩⟩,⟨⟨⟨r39,⟨r40,r41⟩⟩,⟨⟨r42,r43⟩,⟨r44,r45⟩⟩⟩,⟨⟨r46,⟨r47,r48⟩⟩,⟨⟨r49,r50⟩,⟨r51,r52⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCnS {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ℤ}
 (r0:bZAz x17 x9)
 (r1:bZAg x18 x17 x23)
 (r2:bZJ0 x19 x17)
 (r3:bZBt x19 x17 x7 x14)
 (r4:bZBf x20 x19)
 (r5:bZCX x20 x7 x19)
 (r6:bZFJ x1 x2 x10)
 (r7:bZDj x3 x11)
 (r8:bZDj x7 x12)
 (r9:0≤x14)
 (r10:bZE2 x7 x14 x21 x25)
 (r11:bZCB x7 x14 x21 x25)
 (r12:bZAy x23 x21 x13)
 (r13:bZBM x23 x21 x13)
 (r14:0≤x17)
 (r15:bZAz x17 x23)
 (r16:bZE8 x9 x15)
 (r17:bZAt x16 x18)
 (r18:0≤x25)
 (r19:bZDk x25)
 (r20:0≤x27)
 (r21:bZCa x21 x8 x0)
 (r22:bZAt x22 x20)
 (r23:0≤x13)
 (r24:0≤x22+4*x1)
 (r25:bZES x4 x15 x7 x1)
 (r26:bZDu x4 x15 x7 x1)
 (r27:bZCR x5 x21 x13 x16 x7 x1)
 (r28:bZBn x3 x21 x13 x2 x7 x1)
 (r29:bZB3 x3 x21 x13 x2 x7 x1)
 (r30:bZB9 x6 x21 x13 x26 x7 x1)
 (r31:bZFU x6 x21 x13 x26 x7 x1)
 (r32:bZBs x4 x5)
 (r33:bZA2 x4 x5)
 (r34:bZAt x25 x0)
 (r35:bZBf x26 x27)
 (r36:bZE8 x10 x24)
 (r37:bZAz x3 x11)
 (r38:bZPm x6 x4)
 (r39:0≤-1+(-1)*x15+x8+(-2)*x21+(-1)*x7+2*x12+(-1)*x26+2*x2+(-2)*x24)
 (r40:bZD2 x12 x21)
 (r41:(0≤-1+(-1)*x1+x2+(-1)*x10+x13+x21+(-1)*x7+(-1)*x11∨0≤x1+(-1)*x2+x10+(-1)*x13+(-1)*x21+x7+x11))
 : False := by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
  (b 21 (b 10 (b 5 (b 2 jVZ6 (b 3 (l (q (a jVId jVCa))) (b 4 (l jVZ7) jVTj))) (b 7 (b 6 (l jVQk) jVZ1) (b 8 jVZ2 (b 9 jVTk jVCJ)))) (b 15 (b 12 (b 11 (l (q jVh2)) jVQl) (b 13 jVQm (b 14 (l jVrG) jVB2))) (b 18 (b 16 (l (q (a jVg jVBD))) (b 17 jVQn jVQo)) (b 19 jVBv (b 20 jVK1 jVCR))))) (b 31 (b 26 (b 23 (b 22 jVQp jVQq) (b 24 jVCA (b 25 jVTl jVOn))) (b 28 (b 27 jVOo jVQr) (b 29 jVQs (b 30 (l jVrH) jVQt)))) (b 36 (b 33 (b 32 (l jVrI) jVJQ) (b 34 jVK2 (b 35 jVL3 jVL4))) (b 39 (b 37 (l (q (a jVAA jVf))) (b 38 jVZ4 jVh3)) (b 40 (l (q (a jVrJ jVBN))) (b 41 (l jVZ5) (l jVrK)))))))
  (d 40 (uP 0x544e85028) (d 41 (d 38 (s 4 6 9 0x22411511512756) (d 5 (d 33 (s 3 8 20 0xc141608040205462281110204121696d41e01468) (d 1 (uZY 0xfce8cf8ba883727d8e6cd1468c519bba36e2119314) (jU 6392216 0x279b1a771843729d8edcc8c64c319b3c7636ea51d30c))) (d 33 (d 3 (uOq 0xc141608040206462300908204121715541e0090a70) (jU 5345686 0x1f59e38608a9f4802010ca38c3c165f010b0)) (d 1 (jU 5310870 0x7cf19e3d887c9ecf8d31a66012538df9cc) (d 38 (jU 4262290 0xccc6f3459e7969523118946f98c) (uZY 0xfcf843e3ee30dc9f6181f1b38d98228349e37f3822)))))) (d 5 (d 32 (d 1 (jU 5343513 0xf97555d44657980180804550438a8d1f181c10) (jU 6424858 0x7e5eb55eb14c57cc00310c114b5028e0c05353f1c17028)) (jU 5345685 0x2f1f3a7ce1929781248639f8e4cb2b8c14f0)) (d 32 (d 1 (uYU 0x1e1ca39034740a420404a64f700) (uJW 0xf879a3cc2547a0165184822106727dc10)) (d 3 (jU 6390038 0x3f0f9d1f3864a3f02080c7056295349f410b0) (jU 5308694 0xf879a3cc2547c10811814451c9e8450))))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,⟨r16,r17⟩⟩,⟨r18,⟨r19,r20⟩⟩⟩⟩⟩,⟨⟨⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩,⟨⟨r26,r27⟩,⟨r28,⟨r29,r30⟩⟩⟩⟩,⟨⟨⟨r31,r32⟩,⟨r33,⟨r34,r35⟩⟩⟩,⟨⟨r36,⟨r37,r38⟩⟩,⟨r39,⟨r40,r41⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKB:=tree85 d (fun i=>[JB,JC,JD,JE,JF,JG,JH].getD i JB) (fun i=>[(uAB),(uAI),(uHS),(s 3 5 16),(uDk),(uIA),(s 3 7 18),(uNl),(uEs),((fun t=>jU (t%268435456) (t >>> 28))),(uE),(uCx),(uAm),(uF1),(uAA),(uEf),(uCb),(uNk),(s 3 6 21),(s 3 6 22),(uAC),(uGt),(uJ7),(s 3 8 24),(uB6),(uF2),(uA6),(uCD),(uST)].getD i (uAB)) (uAB) 6 3 5
theorem uCnT {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28:ℤ}
 (r0:bZAz x17 x9)
 (r1:bZAg x18 x17 x24)
 (r2:bZJ0 x19 x17)
 (r3:bZGG x19 x17 x7 x14)
 (r4:bZBt x19 x17 x7 x14)
 (r5:bZBf x20 x7)
 (r6:bZBf x20 x19)
 (r7:bZCX x20 x7 x19)
 (r8:bZDS x13 x21)
 (r9:bZFJ x1 x2 x10)
 (r10:bZDj x3 x11)
 (r11:bZDj x7 x12)
 (r12:0≤x14)
 (r13:bZE2 x7 x14 x22 x26)
 (r14:bZCB x7 x14 x22 x26)
 (r15:bZAy x24 x22 x13)
 (r16:bZBM x24 x22 x13)
 (r17:0≤x17)
 (r18:bZAz x17 x24)
 (r19:bZE8 x9 x15)
 (r20:bZAt x16 x18)
 (r21:0≤x26)
 (r22:bZDk x26)
 (r23:0≤x28)
 (r24:bZCa x22 x8 x0)
 (r25:bZEv x22 x8 x0)
 (r26:bZBf x23 x20)
 (r27:bZAt x23 x20)
 (r28:bZHR x23 x2)
 (r29:0≤x13)
 (r30:bZBf x26 x21)
 (r31:0≤x23+4*x1)
 (r32:bZJv x4 x15 x7 x1)
 (r33:bZKA x4 x15 x7 x1)
 (r34:bZCR x5 x22 x13 x16 x7 x1)
 (r35:bZBn x3 x22 x13 x2 x7 x1)
 (r36:bZB3 x3 x22 x13 x2 x7 x1)
 (r37:bZB9 x6 x22 x13 x27 x7 x1)
 (r38:bZFU x6 x22 x13 x27 x7 x1)
 (r39:bZBs x5 x4)
 (r40:bZA2 x4 x5)
 (r41:bZAE x6 x3 x5)
 (r42:bZBf x26 x0)
 (r43:bZAt x26 x0)
 (r44:bZBf x27 x28)
 (r45:bZE8 x10 x25)
 (r46:bZAz x3 x11)
 (r47:bZPm x6 x4)
 (r48:0≤-1+(-1)*x15+x8+(-2)*x22+(-1)*x7+2*x12+(-1)*x27+2*x2+(-2)*x25)
 (r49:bZMJ x22 x26 x8)
 (r50:(0≤x19+(-1)*x23+(-1)*x1+(-1)*x17∨0≤-1+(-1)*x19+x23+x1+x17))
 (r51:bZV x10)
 (r52:bZKh x22 x8 x2 x25)
 (r53:bZa x9)
 (r54:(0≤-1+2*x17+(-1)*x20+x12∨0≤(-2)*x17+x20+(-1)*x12))
 (r55:bZD2 x12 x22)
 (r56:(0≤1+(-1)*x23+(-3)*x2+(-3)*x1+(-1)*x4+(-1)*x7∨0≤-2+x23+3*x2+3*x1+x4+x7))
 (r57:bZV x11)
 (r58:bZKV x1 x10 x11 x13)
 : False := by
 exact Gap74.uci (jYJ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28)
  (ef7 jVQi jVh4 (l (q (a jVId jVCa))) (l jVhz) (l jVZ7) (l (q (a jVS jVF))) jVTj (l jVQk) (l (o jVJx jVLd)) jVZ1 jVZ2 jVTk jVCJ (l (q jVh5)) (l (q jVh6)) (l jVh7) (l (q (a jVTm jVAT))) jVB2 (l (q (a jVg jVBS))) jVQn jVQo jVCT jVL6 jVC4 (l (q jVh8)) (l jVrL) (l (q (a jVU jVl))) jVOp jVTn jVCA (l (q (a jVV jVx))) (l jViA) (l (q (a jVrM jVBY))) (l (q (a jVrN jVCO))) (l (q jViB)) (l jViC) (l jVrO) (l jVrP) (l jVrQ) (l jVrR) jVK2 jVhV jVZ8 jVTo jVQS jVZ9 jVZ4 jVh3 (l (q (a (a (a (a (a (a (a jVFp (v 8)) jVA4) jVF) jVAL) jVm) jV7) jVB8))) (l (o (q (a (a jVDx jVV) (v 8))) (q (a (a jVO jVs) jVA)))) (l (o (q (a (a (a jVh jVR) jVe) jVg)) (q (a (a (a jVF5 jVU) (v 1)) jVT)))) jVFT (l (o (q (a (a (a jVO jVA) jVH) jVv)) (q (a (a (a jVDx (v 8)) (v 2)) jV9)))) jVGX (l (o (q (a (a (a jV2 jVAz) jVl) jVI)) (q (a (a jVAo jVS) jVN)))) (l (o (q jVaA) (q jVaB))) (l (o (q (a (a (a (a jVGW jVDp) jVDP) jVY) jVF)) (q (a (a (a (a jVLf jVC6) jVBF) (v 4)) (v 7))))) jVCb (l (o (q (a (a (a jVQv jVD) jVG) jVk)) (q (a (a (a jVe jVB) jVJ) jVL)))))
  (d 4 (bKB 0x10c94360ebd7897c65e61569f4604b551845ea91eb01e4704138e5f5a5de3ea763e8e00442596397dfa3808dbf73e71e6379e57b52e547be002d7936e02084ca04a9e5c43cd3ccaad09929c7e542cbc48a00b00f33b1f82c5611bfd6104c97e89e4f3e01403ebf5488808484052bb4f30adf5f4604b751465f3009602088c90449f2448e6c2480507debcc65e61569f463d60209565e63d0a580f238ea0082632f559cf507894846108d3cbc7821230109f8810c124c529f2425caa14860231029c0406e810c12898d9a244500890510c08080589401197e2c83958171417275814f81910971456e01c27d11526086bd2a4354c8ad60a0f884811a160851a14aa900282f2448e6c2480507c2a920a1901023c40200e27) (bKB 0x19ba6ea40af3f67563c89aa584e9c501d909abe070102465c274f9c43239f8bde4f0f539c68f787894f2a4c058107e023e73f17bc9e1ea738d1ef0f129e74940b037805111950a53c86475525e79eacac7904884d5c26887e749508f010b39477d79e0cb1fc8e0e45110204d458349ffced70c1367d3a3ea219c59367c2c1f17b5430b0146feed03b862211502280b0832268d29380c0913400e6bf2c83299ec56f4f9c33651d731cb3cde081118c57638f01567eae884c52214101017462c5104690898128450b2012c388eb5214285c9204444a0298f3a941f0c1112088909010a225a50914928c18102040502525c80617f1a558e021089b161c1827622f09240cd48a42c08f1244d40556e618f5ee30a6086739287e4cc223be5d671f7236e414d7cba011342312109011a00294f3883795291888aa512482546da49124d210e287880867cd1888aa5128951b692449348638a1e202097416c85040405d2c01028823428889013047200961c8368524f2f56f4f538c635d01e25256aef0c3cc0dac08a3cf5fbce1e617f5de0048c873a089e8de01044654274fe1ca92504b2282450214a4058a24458b530820201cc0258718084226c5870609d88bc24903352a90a023c4b280a5fe5d0089a10541000e7764f79e2a1d1c02c56c15810700411a8f0813ca47))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨r15,r16⟩⟩,⟨⟨r17,r18⟩,⟨r19,r20⟩⟩⟩,⟨⟨⟨r21,r22⟩,⟨r23,r24⟩⟩,⟨⟨r25,r26⟩,⟨r27,r28⟩⟩⟩⟩⟩,⟨⟨⟨⟨r29,⟨r30,r31⟩⟩,⟨⟨r32,r33⟩,⟨r34,r35⟩⟩⟩,⟨⟨⟨r36,r37⟩,⟨r38,r39⟩⟩,⟨⟨r40,r41⟩,⟨r42,r43⟩⟩⟩⟩,⟨⟨⟨r44,⟨r45,r46⟩⟩,⟨⟨r47,r48⟩,⟨r49,r50⟩⟩⟩,⟨⟨⟨r51,r52⟩,⟨r53,r54⟩⟩,⟨⟨r55,r56⟩,⟨r57,r58⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKC:=tree85 d (fun i=>[JI,JJ,JK,JL,JM,JN,JO,JP].getD i JI) (fun i=>[(s 4 7 8),((fun t=>jU (t%268435456) (t >>> 28))),(s 3 6 15),(uCb),(uU0),(s 3 5 15),(uDc),(s 4 8 10),(uAw),(uCP),(uVk),(s 3 8 19),(s 3 9 19),(s 3 8 18),(uQB),(uBH),(s 3 6 17),(uOK),(s 2 9 26),(uZD)].getD i (s 4 7 8)) (s 4 7 8) 6 3 5
theorem uCnU {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ℤ}
 (r0:bZAz x16 x8)
 (r1:0≤x17)
 (r2:bZIh x17 x16 x23)
 (r3:bZAg x17 x16 x23)
 (r4:bZH7 x18 x16)
 (r5:bZGF x18 x16 x6 x13)
 (r6:bZBa x18 x16 x6 x13)
 (r7:bZJk x19 x6)
 (r8:bZBf x19 x18)
 (r9:bZDH x19 x6 x18)
 (r10:bZDW x12 x20)
 (r11:bZFJ x1 x2 x9)
 (r12:bZDj x3 x10)
 (r13:bZDj x6 x11)
 (r14:bZAf x6 x11)
 (r15:0≤1+x13)
 (r16:bZCB x6 x13 x21 x25)
 (r17:bZAy x23 x21 x12)
 (r18:bZBM x23 x21 x12)
 (r19:0≤x16)
 (r20:bZAz x16 x23)
 (r21:bZIQ x8 x14)
 (r22:bZIx x15 x17)
 (r23:0≤x25)
 (r24:bZDk x25)
 (r25:0≤x27)
 (r26:bZCa x21 x7 x0)
 (r27:bZEv x21 x7 x0)
 (r28:bZAt x22 x19)
 (r29:0≤x12)
 (r30:bZAt x25 x20)
 (r31:0≤x22+4*x1)
 (r32:bZES x4 x14 x6 x1)
 (r33:bZDu x4 x14 x6 x1)
 (r34:bZCR x5 x21 x12 x15 x6 x1)
 (r35:bZBn x3 x21 x12 x2 x6 x1)
 (r36:bZB3 x3 x21 x12 x2 x6 x1)
 (r37:bZBs x4 x5)
 (r38:bZA2 x4 x5)
 (r39:bZBf x25 x0)
 (r40:bZAt x25 x0)
 (r41:bZBf x26 x27)
 (r42:bZE8 x9 x24)
 (r43:bZAz x3 x10)
 (r44:0≤-5+(-1)*x14+x7+(-2)*x21+(-1)*x6+2*x11+(-1)*x26+2*x2+(-2)*x24)
 (r45:(0≤-1+(-1)*x17+x16+(-2)*x23+x12+x25+x7∨0≤x17+(-1)*x16+2*x23+(-1)*x12+(-1)*x25+(-1)*x7))
 (r46:(0≤-3+(-1)*x21+(-1)*x17+2*x25+2*x7+(-1)*x4+(-2)*x6+(-4)*x1+(-1)*x5∨0≤2+x21+x17+(-2)*x25+(-2)*x7+x4+2*x6+4*x1+x5))
 (r47:bZL9 x21 x12 x25 x7)
 (r48:bZI7 x6 x11 x1)
 (r49:(0≤-3+x16+x6+(-1)*x13+(-1)*x19+(-1)*x1+(-1)*x9+x10+(-1)*x14+(-1)*x21+x7+x4+(-1)*x12∨0≤2+(-1)*x16+(-1)*x6+x13+x19+x1+x9+(-1)*x10+x14+x21+(-1)*x7+(-1)*x4+x12))
 (r50:(0≤-3+3*x1+(-1)*x9+x10+2*x6+(-2)*x21+(-1)*x14+x4+(-1)*x12∨0≤2+(-3)*x1+x9+(-1)*x10+(-2)*x6+2*x21+x14+(-1)*x4+x12))
 (r51:(0≤-3+3*x16+(-1)*x13+(-1)*x14+x4+x1∨0≤2+(-3)*x16+x13+x14+(-1)*x4+(-1)*x1))
 (r52:(0≤-1+(-1)*x21+x25+x16+x7∨0≤x21+(-1)*x25+(-1)*x16+(-1)*x7))
 (r53:bZD2 x11 x21)
 : False := by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
  (ef2 jVQw jVB2 (l (q (a jVaC jVU))) (l (o jVCk (q (a jVaD jVR)))) (l jVrS) (l (q (a (a (a jVQx jVAn) jVQ) jVL))) (l (o jVOq (q jVrT))) (l (q (a jVOr jVQ))) jVaF (l jVrU) (l (o jVLk jVDa)) (l (q (a (a jVZ0 jVH) jV6))) (l (q (a (v 3) jVAA))) jVQy jVQz (l (q jVJL)) (l jVrV) (l (q (a (a jVU jVx) jVAP))) (l (q (a (a jVR jVW) jVAL))) jVCP (l (q (a jVr jVBD))) (l jViD) (l jVrW) jVBv jVK1 jVCR (l jVrX) (l (q (a (a jVx jVAk) (v 0)))) (l jVQ0) jVEl (l jViE) jVTl (l (q (a (a (a jVAu jVq) jVAx) jVBY))) (l (q (a jViF jVCO))) (l (q (a (a (a (a jVZT jVAP) jVM) jVAx) jVBY))) (l (q (a (a (a (a (a (v 3) jVx) jVAP) jVH) (v 6)) jVBR))) (l (q (a (a (a (a (a jVP jVW) jVAL) (v 2)) jVQ) jVBs))) jVJQ jVK2 jVZ3 jVL3 jVL4 (l (q (a jVAF jVf))) (l (q (a jVP jVAG))) (l (q (a (a (a (a (a (a (a (a jVBU jVq) (v 7)) jVA6) jVQ) jVAH) jVs) jV7) jVBN))) (l (o (q (a (a (a (a (a jVFq jVc) jVA2) jVI) jVv) (v 7))) (q (a (a (a (a (a jVT jVr) jVBD) jVN) jV9) jVF)))) (l (o (q (a (a (a (a (a (a (a (a jVAa jVx) jVg) jVCG) jVAk) jVY) jVAy) jVCO) jVE)) (q (a (a (a (a (a (a (a (a (k 2) jVW) jVT) jVB8) jVAh) (v 4)) jVAx) jVBY) (v 5))))) (l (o (q (a (a (a jVHM jVN) jVv) (v 7))) (q (a (a (a jVW jVI) jV9) jVF)))) (l (o (q (a (a jVJS jVG) jVe)) (q (a (a (v 6) jVJ) (v 1))))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a jVAa jVc) (v 6)) jVk) jVi) jVe) jVC) jVB) jVq) jVx) (v 7)) (v 4)) jVN)) (q (a (a (a (a (a (a (a (a (a (a (a jVZj jVQ) jVL) jVh) (v 1)) (v 9)) jVD) jVK) jVW) jVF) jVY) jVI)))) (l (o (q (a (a (a (a (a (a (a (a jVAa jVBF) jVC) jVB) jVAx) jVA6) jVq) (v 4)) jVN)) (q (a (a (a (a (a (a (a (a (k 2) jVDP) (v 9)) jVD) jVAy) jVBX) jVK) jVY) jVI)))) (l (o (q (a (a (a (a (a jVAa jVFF) jVk) jVq) (v 4)) (v 1))) (q (a (a (a (a (a (k 2) jVHS) jVL) jVK) jVY) jVe)))) (l (o (q (a (a (a jVHM jVv) jVc) (v 7))) (q (a (a (a jVW jV9) jVr) jVF)))) (l (o (q (a jVHO jVx)) (q (a jVJ jVW)))))
  (d 38 (bKC 0x9583112cc3342b00a8cee7bb089dc768968a452ab895dc6844c7e55521854d838090a0721f6084c662c060e4482ae0612ea036c212101c12378c50340c0100421a0748080110e4346480944a0551c056ce308b0d870180d8442824c18069d121cf042835c0265f2f3fbcfd7f0fc1f74f2208f87e07c9f32f11defe885d3c0b95f21ebe79e61f0f345ba029383dc843ebaa300449f9b40f5624274ef875e41004efcfa80a70e65383109080521f6084c662c060e4482ae0612824a026d61023c62215b2baa8290821b00287efc7caef44af2ef5cb6bbb71d008826d80a32422138784660bc532066a62c8508c9a1454981890101a5401a370cf739bc74a7596c38a727892dde7b86258081132c1407a0a4c17243d4d42e0e58265e50da2981ef178c14f0d0cf14a04de03004c01c270dcc019844b1c0c091a1058830222119060cf0362480251f212518136885d23504e059305c5c3024dc2492ed6a0ac71c8060251a0d87e47ac59c27c42881c0e31) (bKC 0x4ac17b106c8538e7ba7193c9d2392c662025313ac89d5093a1a69e38da85901882664380f38df75ccbcba8e8c6c432ba2ea8a74528d8e72fa8b40ae7f0a9d41408184a1d54904a14ca24249819ca940265f24310480d490084812005504042050388381a044914c3a6c3dc445c2e360783a97e37c479bc637c6f29471ad608c2ddd0df1186284a621bf5deba238c40e23f8be2797862f8bd109c969891cb895f4803091927d75d794001884660380f20dd349169949155865048a31006a1ca1b574a1596a042895016ff9335886c853037574acb502144a80b7fc947ef628e60565df8208615c5ee385db8a0085df07df8df71969509ace31a200a0e73beed458028c4ca8541f5c191251fbd9e48e977c8e004425717b8e176cae021771df2e41501b08101289ee5b2003091940803e22f))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨⟨r16,r17⟩,⟨r18,r19⟩⟩⟩,⟨⟨r20,⟨r21,r22⟩⟩,⟨⟨r23,r24⟩,⟨r25,r26⟩⟩⟩⟩⟩,⟨⟨⟨⟨r27,⟨r28,r29⟩⟩,⟨r30,⟨r31,r32⟩⟩⟩,⟨⟨r33,⟨r34,r35⟩⟩,⟨⟨r36,r37⟩,⟨r38,r39⟩⟩⟩⟩,⟨⟨⟨r40,⟨r41,r42⟩⟩,⟨⟨r43,r44⟩,⟨r45,r46⟩⟩⟩,⟨⟨r47,⟨r48,r49⟩⟩,⟨⟨r50,r51⟩,⟨r52,r53⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKD:=tree85 d (fun i=>[JQ,JR,JS,JT,JU,JV,JW,JX,JY,JZ,Ja,Jb,Jc,Jd,Je,Jf,Jg,Jh,Ji,Jj].getD i JQ) (fun i=>[(uAI),(uBL),(uBg),(uOy),(uCt),(uMi),(uAd),(uJi),(uYN),(uCT),(uJf),(uEr),(uBm),((fun t=>jU (t%268435456) (t >>> 28))),(uGV),(uKy),(uDl),(uCb),(uAm),(uIE),(uOA),(uBP),(uNk),(uCB),(uBV),(uNe),(uJg),(uBO),(uEA),(uDc),(uQB),(uJ8),(uU3),(uDK),(uLc),(uLg),(uEs),(uEJ),(uDG),(uSc),(uC8),(uJY),(uKk),(s 3 10 22),(uGt),(s 3 8 24),(uDd),(uVh),(s 3 10 23),(uSF),(uFz),(uVI),(uDx),(uFs),(uCG),(uWU),(uAB),(uQd),(uBh),(uB0),(uCX),(uM3),(uGy),(uKi),(uDh),(uAz),(uA2),(uDn),(uBI),(uNn),(uEf),(uKj),(uL),(uKf),(uET),(uBW),(uAr),(uAA),(uEh),(uQc),(uER),(s 3 8 23),(uA6),(uU0),(uCx),(s 3 8 18),(uDr),(uIU),(uYY),(uG),(uGl),(uDL),(uGn),(uZH),(uB7),(uE),(uDb),(uPu),(uAx),(uMK),(uR),(uUm),(uGX),(uHe),(uEu),(uBH),(uAU),(uID),(uGp),(s 4 7 20),(uOw),(uJU),(uBk),(uIB),(uME),(uYf),(uFY),(uCM),(uOG),(uUj),(s 3 10 25),(uFy),(uBb),(uMC),(uSE),(uAZ),(uSZ),(uNl),(uEy),(uSb),(s 4 6 12),(uEB),(uCw),(uYO),(uFr),(uMD),(uAC)].getD i (uAI)) (uAI) 7 5 8
theorem uCnV {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28:ℤ}
 (r0:bZAz x17 x9)
 (r1:0≤x18)
 (r2:bZIh x18 x17 x24)
 (r3:bZAg x18 x17 x24)
 (r4:bZH7 x19 x17)
 (r5:bZGF x19 x17 x7 x14)
 (r6:bZBa x19 x17 x7 x14)
 (r7:bZJk x20 x7)
 (r8:bZBf x20 x19)
 (r9:bZDH x20 x7 x19)
 (r10:bZDW x13 x21)
 (r11:bZFJ x1 x2 x10)
 (r12:bZDj x3 x11)
 (r13:bZDj x7 x12)
 (r14:bZAf x7 x12)
 (r15:0≤1+x14)
 (r16:bZE2 x7 x14 x22 x26)
 (r17:bZCB x7 x14 x22 x26)
 (r18:bZAy x24 x22 x13)
 (r19:bZBM x24 x22 x13)
 (r20:0≤x17)
 (r21:bZAz x17 x24)
 (r22:bZIQ x9 x15)
 (r23:bZIx x16 x18)
 (r24:0≤x26)
 (r25:bZDk x26)
 (r26:0≤x28)
 (r27:bZCa x22 x8 x0)
 (r28:bZEv x22 x8 x0)
 (r29:bZAt x23 x20)
 (r30:bZHR x23 x2)
 (r31:0≤x13)
 (r32:bZAt x26 x21)
 (r33:bZKO x17 x15)
 (r34:0≤x23+4*x1)
 (r35:bZES x4 x15 x7 x1)
 (r36:bZDu x4 x15 x7 x1)
 (r37:bZCR x5 x22 x13 x16 x7 x1)
 (r38:bZBn x3 x22 x13 x2 x7 x1)
 (r39:bZB3 x3 x22 x13 x2 x7 x1)
 (r40:bZFU x6 x22 x13 x27 x7 x1)
 (r41:bZBs x4 x5)
 (r42:bZA2 x4 x5)
 (r43:bZAE x6 x3 x5)
 (r44:bZBf x26 x0)
 (r45:bZAt x26 x0)
 (r46:bZBf x27 x28)
 (r47:bZE8 x10 x25)
 (r48:bZAz x3 x11)
 (r49:0≤-4+(-1)*x15+x8+(-2)*x22+(-1)*x7+2*x12+(-1)*x27+2*x2+(-2)*x25)
 (r50:(0≤2+3*x17+(-1)*x20+(-1)*x1∨0≤-3+(-3)*x17+x20+x1))
 (r51:(0≤-1+(-1)*x24+(-1)*x23+(-3)*x2+(-1)*x1∨0≤x24+x23+3*x2+x1))
 (r52:bZV x4)
 (r53:bZBP x17 x9)
 (r54:bZa x12)
 (r55:bZV x22)
 (r56:bZV x11)
 (r57:bZV x10)
 (r58:bZBC x7 x12)
 (r59:bZV x12)
 (r60:bZPH x1 x2 x10)
 (r61:bZDy x10)
 (r62:bZa x11)
 (r63:(0≤-1+(-3)*x1+(-1)*x10+(-1)*x23∨0≤3*x1+x10+x23))
 (r64:bZDy x15)
 (r65:(0≤-1+x12+(-1)*x22+x26+x8∨0≤(-1)*x12+x22+(-1)*x26+(-1)*x8))
 (r66:(0≤-1+x12+(-1)*x26+(-1)*x8+x4+(-1)*x5+x13∨0≤(-1)*x12+x26+x8+(-1)*x4+x5+(-1)*x13))
 (r67:bZFc x12)
 (r68:bZa x9)
 (r69:bZBK x4)
 (r70:bZJO x25)
 (r71:bZCi x16)
 (r72:bZBK x1)
 (r73:bZMh x12 x22 x24 x13 x8)
 (r74:bZF9 x7 x12 x8 x0)
 (r75:(0≤-1+(-1)*x1+(-2)*x2+(-1)*x10+(-1)*x23∨0≤x1+2*x2+x10+x23))
 (r76:(0≤-1+(-1)*x1+(-1)*x2+(-2)*x10+(-1)*x23∨0≤x1+x2+2*x10+x23))
 (r77:bZI7 x7 x12 x1)
 (r78:bZD2 x12 x22)
 (r79:(0≤-2+(-1)*x10+x11+(-1)*x22+(-1)*x13∨0≤1+x10+(-1)*x11+x22+x13))
 (r80:(0≤-1+(-1)*x1+x2+(-1)*x10+x17+(-1)*x7+(-1)*x11∨0≤x1+(-1)*x2+x10+(-1)*x17+x7+x11))
 : False := by
 exact Gap74.uci (jYJ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28)
  (efAT jVQi jVBo (l (q (a (a jVZ jVAo) jVf))) jVh4 (l (q (a jVOr jVCa))) (l (q jVrY)) jViG (l (q (a jVTq jVF))) jVTj jViH (l (o jVMt jVDB)) jVZ1 jVZ2 jVTk jVOm (l (q jVL8)) (l (q jVh5)) (l (q jVh6)) (l jVh7) (l (q (a jVTm jVAT))) jVB2 (l (q (a jVg jVBS))) (l jViI) (l jViJ) jVCT jVL6 jVC4 (l (q jVh8)) (l jVrL) jVOp jVTn jVCA (l (q (a jVs jVW))) (l (o jVCk (q (a jVFt jVM)))) (l jViA) jVOn jVOo (l (q jViB)) (l jViC) (l jVrO) (l jVrQ) jVJQ jVK2 jVhV jVZ8 jVTo jVQS jVZ9 jVZ4 (l (q (a (a (a (a (a (a (a (a jVBE jVo) (v 8)) jVA4) jVF) jVAL) jVm) jV7) jVB8))) (l (o (q (a (a (a (k 2) jVFb) jVl) jVe)) (q (a (a (a jVAa jVGh) jVS) (v 1))))) (l (o (q (a (a (a jVFl jVR) jVDp) jVe)) (q (a (a (a jVf jVU) jVC6) (v 1))))) jVL9 (l (o (q (a jVFq (v 9))) (q (a jVT jVC)))) jVCd (l jVTr) jVCb jVFT (l (o (q jVaI) (q jVaJ))) jVDM (l (o (q (a (a jVe jVH) jVAG)) (q (a (a jVQv (v 2)) jVAA)))) (l jVZd) jVES (l (o (q (a (a (a jV2 jVDP) jVD) jVR)) (q (a (a jVBF jVB) jVU)))) (l jViK) (l (o (q (a (a jVaA jVV) (v 8))) (q (a (a jVaB jVs) jVA)))) (l (o (q (a (a (a (a (a jVEE jVs) jVA) (v 4)) jVE) jVL)) (q (a (a (a (a (a jVN jVV) (v 8)) jVY) (v 5)) jVk)))) (l (o (q (a jVAa jVN)) (q (a (k 2) jVI)))) jVGX (l (o (q (a (k 2) jVY)) (q (a jVAa (v 4))))) (l (o (q (a jVBU jV9)) (q (a (k 4) jVv)))) (l jVaK) (l jVaL) (l (o (q (a (a (a jVaA jVp) jVL) (v 8))) (q (a (a (a jVaB jVf) jVk) jVA)))) (l (o (q (a (a jVaM jVA) jVj)) (q (a (a jVaN (v 8)) (v 0))))) (l (o (q (a (a (a jVKA jV8) jVD) jVR)) (q (a (a (a (v 1) jV7) jVB) jVU)))) (l (o (q (a (a (a jVKA jVH) jVAA) jVR)) (q (a (a (a (v 1) (v 2)) jVAG) jVU)))) (l (o (q (a (a jVK3 jVI) jVe)) (q (a (a (v 7) jVN) (v 1))))) (l (o (q jVaA) (q jVaB))) (l (o (q (a (a (a jVZc jVG) jVb) jVk)) (q (a (a (a jVLy jVJ) jVO) jVL)))) (l (o (q (a (a (a (a (a jVKA (v 2)) jVD) jVT) jVF) jVJ)) (q (a (a (a (a jVYx jVB) jVg) (v 7)) jVG)))))
  (d 43 (d 50 (uAI 0x8f24346364) (d 9 (bKD 0xa4d8fcf47b774f2f539799ce72794b80094a66e74e110678762f7ec9bcd868f37a7b2e80995a360c7e8687656ea66708292120d83781747a7ca2aa7e0a5751aa943c130513a699149045a8e809857ac379cfe870a3c9973e1ce974665d05d249931e275385629e0c93118809c42409241213f1666cbc31e0c09f468e418048f4851f12f9e0e334221586f721efe5ea759d5a4f00c894a739423d1f80804bbf36383d0a033f6dcf27a9c9e6718cf249de9fa78358aae0931ace782888cc8641bd1aa2182450c04281023318c9a552a64a03c8c2511e3db5a797a9d67569167518b5c69f00e8870616bc678ef4727d6793e7085e3b6b567f4cc8cfe189058234c99610d43f993fcab1c5c23938b80e039381d430e11d9d47239382a2f2e5398681dc501871a3930c70c13b94c30cf657000310ca69d34f8372ce34ba3d1c8c18826703d0de71b4b19c613f2b18cf07c003232b5e1e1d1f2016ce0a313321886ff6f187984de7c0146259d254b978f047808433b33c3d3b383a343e1030b1cba3524622734240a91c03417df9bc30dc66bafac785ea9b565bb68d4bd0a0ad52afc2b0afcb09bc7d5cbeb3d72d23ec9aaab32d30bd6a81284f06421176aae4be92802b42105423b422799bc978cf0c146d190c0271f2287f25f38480fe25f2facd9f6479847df57abcd1a3015ebc64bc7efaf3c2d06ff11eb7a7b08e379b0d368efb030b46c196c442d88ed0d07c7ac47b01b82f1418324c4028c2a8902a905413903c33ae301dc713027482807c9a8f0449d1a9a3113978222e58e01c02e2fc62faae78b22f54dab367df60952761624a452a54b88e3b01900f0237) (d 10 (d 56 (d 6 (jU 4262296 0x3f731ec5bbc01a625c00478f1e37b028bc) (uNk 0x1fbc61e616f7c01462595255b978f042f8)) (d 60 (bKD 0xa80cfaf2f30ac9a9d184a3001673acdab00f0977ae5c82932708109a99a9b2806067860faf2f5384e7413005224b28e758105d204231c7eb3d7cc6705b9d44c01c614aa6c5a5a7d8105d502917e07) (d 41 (d 3 (bKD 0x15211ca19f38f7f3e5f79e177a259fe3c85c0190976387df29702915e4462f0f06fb898bc62d8f4dc215721d51efaab81462a482c0dedc6f8fb62a582884e93a7aa02c6802852a463a78d92b6a1e0c0242a1b86f7c3cf7e675f0c38b4f343be34da8000156ad7871efb4f05012150c837b940d08874010200812088c8090439050021488a0505170b8602c74986c45dd9e9a1f3703316d78b0f17454b8b5b4b8c54a7d05064abac180484c310dee3cf5d27466644a4a3114af3307161db49e1190f1e9bdb4b31212a934ed04c641221a2ed5aa439b32dd0f0b4839b38e06310a01084d808b0bc13849004be98993053bd8583fdf2106d1c620c1182030202138239a3ab8b8c82043b984c39de9a1d87c7d6dbe98e38609be5a321887f1c559fac231ef0500412852c380c044cc6e40d0828283960f0df72848642318142846349413e2020452d068778cb84e1bc724539658cf48e08ab08e14f7aab02805490581bc49023404588b070a0b8238a3a888808a020333984c39c2bb133cf5c75e8d3bb0f343c6348b57428581c7936da7828090a8621be01909909060100a49c81005cc4c4c62c1e1bf05082cb38b86f663ad69f98eb0349ef29ac08214241306f1214f27e6e4a7242256535ca9251a091054afa74c870dc66da93c311ae31) (bKD 0x20951d89d5cf89c44e6847398ac0266383e1401f31e84d4f855c988c431d20182404806224c6012d2518122124d12a4c1304f179cf92c43930f103454a9b6381812686da906464c9942850e7361288f4888ec063084802108ac8c25b12044445c2c0c4646050298b4900d03b9292e1b0e03011321c90311830184818a0a0a0e3998545ddca11f31df9c378f0f16cc593c78c808b4c7be1701042854290df0ce23cff93f9f78f8bf5e763cccaf941423d9785874030951b656787f9f40a3010614302286fe17c3f2fcf09ef12c7f06234e7833c20295a9f7e7f9400b4bfbe41c620c1102030a13821521238a088b0b0c02043b98545de0d111d00820104844c8121097085004524e4a5c5c6059d2c302de9fbc3ef82b58c6f8249802003860bd8821095772884399f67cbabc2632413492a1f6099e853e7926ab0ab0acb3c23e0d862262f0f06fb898bc9c764d37083673184cf7cf61780a315281786ffd560be6fb9f0a5c08522445077dcaaa2a40f9f28dd7e97806211990dc37a11ee8020cb0d80b00751110688cea1c2ce9c252949d040680bb2729c86e57d3ef1f78562dcc3de984e27808038c2dbc842312e84a8f4f7afa38a4a48a8aa4b7018e2b286c082101578a53f97ce1a4c9c01617638661441e79e5f38dc0f09ca7c6473e6cde79f5e8ec7b128e31a8e3ce0b4b1af12738278193928e3395e7cde0787651c40d1f5d9e830e1415cd2aaa284252205cae5b3c1bc8c2c27fca110ca1a0280a50220a0d4a50501c4a85060b054040c0498a619937186cf9b5ddc5ca9b99c496d7a1739c4f06d6d5c637276f0f0c097dfe5e6259b4ad78633704a952bc5b71884049e9ab8a86320428514642841523e35)) (bKD 0x3e3f0621163779a36ee9ab7369a9b7021a9b39ae0b61a62c48c44d830090a86a1bde9b08dd10c122860214285043424479973650204498273defdb3f3dbcf27eb9f26e79f3a8dc9a1276704ff1e2a5392a5710199e712456f93a327246af02d2716b00d572db08487b9492a0308f5a7a673ff2fe1c845c25b723124612701321f053c2ed130eefc97c07251f55f9c379f1e4c5c19c838cb4c7bf160104284c260dee871e7ce7cfafce39e0dbcb58ff1c14b55b1349cc37ad68169df9a5bed8f3a33fc9f186593e324f46c300fc31106ef0a0b39d32ec84a80c55ea3897462683e5c3c5c454876a83c1d0be9f7d1fc27b3ecca79729ecd2cb3c404334f3332de4c4fa9324b61a1cf757e3be727d6793e72cf59e00169d965f8c1f70d85b0acefc14a2a032115b8d53e2ebf7f23e461db83e9d3d3af8f3a605d174e2f7ced80c4eb9118a7f4166f91542083b1410c3c09190fe57e12806f8785c29d08baf97f7ee57d59b84f6e56a655e50515a7595938589f54946c3239eb4669d17afefb9f461c17ae4d59f5020b93279cc2fb0a0b938191b78e4d50432621206e040e385028524f41833eba797afcc29c67999655694eaa9d4703832730e1767a11447a7cfc1c8e361f9bf1beb8f3d79f88e3f87eda748e9a379830b27e5976f5ccb79e1931b0d8db862385ef662333a65668319b5d03318c061329e7dc34566f33d86230d838090b87c1bd523a30185ec33f7e6d8b978da4aeba6dc8412b612c3e95d37858a543c3117e37d386031af8acdcfcfc271f9e1cda7456a4085c7871ea6cf9f3e5f9e1121b0c4d38e0edcf9ae266e2e16da706b70c0c962e1efb6b6aeee4e0d0cd86667c546bcf5e9cb13c4e4ab1f6147a79021909cd3ebd5ea76f91c4486c3634f387deb89978b85c39e9c1adc303258b87bedadabbb938343361919f32e50d245ada3f8fdfb8787838897978b9f88b809a0202baede0c434261906f3320197dbe278c133e64743012b50b6713e2a55811197921783e75f99f0b8fc3ee5cbbf0864f9a3ee17af97eca2e7c0bc1b996697d3ba777f1b3ee335bab3845e61d363a1d1cabc0518a150c4378619f7bc4c3389e4c247a7ccecd253030a44c78fa8b16cca799e7170d86e0bc57ce7fe70ae3c1c0cf7a574ea9ea0a11838bbfb3b272de5794546c1ca465c3d0de4f)))) (d 73 JW (d 52 (bKD 0xa44ad202247427a15fa3d2db984a92a4bc09a32ef1318a5982b0906383153d65e60274ac461e0c7c118c5e237188428fdc2486c88a1124681022a0988462d69122410301cac2846e18d0de6f187989eb085220f002d21f98e52f202121e08225341806f1a1bcde30f31fc4f08c0058de5294bc4081b09117bf03393ff9e99f2ede1ea32599c4448f49f4194d195f3389b93205c89d9a5a61c0dfe1e7ae4e8095884c3d603413829f0b03790202743e182ae1df28316149538e082910455aa662e41014290a05008035321a06f2787bf2e171785ceabc3c61841062bb5d4f51bc6049409ab80c50bc0196734581283cab15a462a4740a041040ff39faf1bdc8f32ac7a4d189ea748c351a9a34dab0149d770723ffc9e96dcc812b128803c1e1d412a47ae9981b9240a8ff89ffd84f6ed68b7441a3cc6828b91a6416448e5a7a609c4304ce586a7dc307c379bc61e654fb18d220f0004eb0f7a143de4042c3c1044a6c330de7c379b3871e1da3c722a20e0049e8a79f790455008125361786f0223) (bKD 0x4b373a4c3f063e119bc239e8f4499423b1ec4a3c8ec51d0c520a3a6828f443aba5a2e8e0720bd088f9162e4328d231089e19a91181a57f9bbe7d4acbd470ba8d54b6d4db5b8a4e8a67c39636152b7425406c8620638181a484d80c30c889122851e010891130a11b8c9640638181a282da986220589224f0c28440504e7bd48f181468140a8984594a14438848e8589982455e89a40430101b4a410915506145400e2972c9c762b02133d0250566581283e61ea69b9faf3e4e92f16ae203ace4b8c0909e7cfbc2454ea80d3ffcbb2ecf24b09acb11394440c538bb6b3f130138af4275f90832723aced529f116578014d2a344ecd162a00f1f8269d8506c2e1aeb55019b20a75d711c11c540d1cb1456041b3f0c1d53f39b17a1808112426861a04450b47260e2975a8424f188a340a054c866a4101250a25062626f821414661728f8ed3d6e3cbf3c3ab26a3fc1a42e3d28f5366cf99218c58ac2a0c943e77b56f1f2fe7c3d5cdacab87462f1f477373f31a1c5958d8609fc307234a0710c230b0cc4613098bc6f931bc462d1793d82b4ee5d37066242444c0726f2c9c762b02133d0250566581283e6a51c9f3fef93e4ca3ebf38e7ae5903c93e38f3a9d89a4e61b8539d0304bee7d5fa7425c183e39fb106579e1c1c48935c14fc00a3342a1806f0ca74cf0e5f09d789f8f1233f932124042863cd54004d5c1082225500d92b8a74af0e5f3c89ca7827363f73f120213f04eed0c4cd9c781112d806c95d4aa03211e3cb17110d0701864353f706183493d2a13afdcb704491604a0f0247)))))) (d 55 (bKD 0x929474549e846f986040c0674a606012616211138a600898b83211c9d7e8c74ae51ebccd1f4bd14434d34c3130fbf478542bdf26bb303e0fa6318a558c3f03c1a61efc9af7345ecd28214b2d71c3f41e0a3261c1186f9c9e1009bf90c10606ea983362e253006d839e1a3f596399062a1c1aa0020918583a1be4d811d053c0a5fe28ec21d65c850a25406af754689a5f1e8234f589e3048f98886478633c0570857383210cd7ded3f8be38914e43e04c8f282455a45f05a1850bbd2a152256901123830beecdf5cbe72571ec991e4f4c700009bef84db5c0522bcbdd37acbcc8967c01e0f0ea1182df781b940240cf34a4be3d0451f13c6099f33110c8f0c6780ae10ae70617b7f796158eb9bc2e523de19c68aeb03d2e410ef1364780bd6f8f3d7ba347979912cf843c1e1d40205bef0372004e31cec021344d3954068a3453f8bc66b90052e18230c30a28acbcfe308d6bfbdaf90104904114f2182051458341bd0c61aa31aa681401dab44d3954064a8630d518d5340a00ed54a684308a90421900c59ea80cc509d069a8388554841804122633037214021306257804632600a8bbaa313e2ce41e21780082e7272005963ce4d1cf2c8c1ba03c381110600188ba3414018454a04c1bd5109d89219a286813a2428e7a30548fa93255) (d 50 (uAI 0x8f24346364) (d 6 (bKD 0x6c145212428237778c4f18267ccbb0221a3c7193c017ad44a12bcfccf6397ce18f7d3e554a5563a3a3e95f0876a2970a027892141b9dec37b15e6094c7c98798de0796a89c0410a130a03783139ac060b00600c6c19806081278602048c061188602a6fcb00782d4a82a26187ef1c837cc5caf970b3d7df71726310be98ac5d5d7e9ee2af911a5d1d373c1ca46603f0dea5382484a80c4df922e202a0ea08808670f860ca4f6dfc7862f1824a07aa18a013d178432c830896b8ebf3358499848221e095d204922b94ccad2f0280d488581bd6fa8f725c817c5c246472ebce5e01c77e2afe3b30b15e2c14d7cb14310950b23a9b52bca94a0aa16bb712948e9a960855cd0317ba12a033dbbfc3178c12940f4072152524178432c830896bb6bf508642054380ac0288ea548992a970200d490501bc8e9a8571152a40941075e837eb59708e0807a247010427e8dbb389748c23a143a75406949cfae44e2273413d62072099264e0f850085cfa13d3f1f178c16b04e00a44704608e0797b78be8a0099cbc88602024821b050410216ac58b181999842e3c1908b58e060698131246298643041b6381198322c2511e359c9e3214205b4f55e5c828b3d4a30a53c43e5c73c05c207c2f89413b2940442a210358c22218080924265482120408112f1c9842e3d1f36a3f3d846c7118463e9f4e444691384633cb931d69ae3c313bf31a40430101b8a4109150860c28c0e297363088860202498b904245d4b065c3bc7a4709e138408e048569ceb17c038dfca9224243b211c28b00126ef400d7ee4e089c5644d6ad849e2889c026b8204061e130c77f7a7c23f1979937b9c69f38d383194a04d8f09463a12a0339604d031c0cd2136cc581122548e144889846dbff3d2c4e1198e118087ccd1d01194231475266394e93acc2e6cf12b46028680a00911842c5082853461a0b098c1335f9488414944ab214541414246061abaa0373aae1ba05924c4302003dde1601845098421bc79d6bc37b117254d30d130124f7bd170104284c270de21b543010124c5c82122c5c4a600db0724a090c50b902da7ca2959e48f2c18128988e00271a392d3838d1c1a817b25e08c8562459598223c114294ab4769c42467e5d42a58214e852a14209337a0549702b00604884023804293f004a307997cea0a4a8103023a0a4824c9d5cf43f09c217869a92544cd93b3a34349a02363e5d) (bKD 0xd829293a96488c8644844642480a447529c12429b1bf4c470403d11816e1011c7f26314c0fc3f91b4dc88180201470440b11802140ab202c90921bad9c0642129a75d4fc4e2f9c3cb93221c78910581a367c956613407dda4198b90a10317b89214d6dfac8b880ddc2208b908230b11c885308217956a7d33178c237bc3149e51031832fbcab9848b5d6a909404d412924e89e88964519c260458bafc645b28d84509e790a7362f430102a208c8a0425ca4124581c52e0cabcb17219487519001085c5860cabf2c415dfc207947178c604323a6aa29a4fd308d9f8b0f6c7ed058681a083d12c5a2404190500d828a4de2422306107e712910908c9c860901058998186afb49e485ac2c6c4cc081c7e6c9115169914d256004a0bc12faefc63c18a6ba31a94132c6174d271a485204b03e7262a888602047110b4628163182e41c52e0cdde26408d14040890a1420a91f948e9a960855cd0317b9773e3b1e2b963c19106312072025592cbe314984f01c18490b197a9ce35852ba63a784b372f2e692833c227fe619e496786a868ae4c353a316d6789c6b1429e0a3232e1686f44d09c85385414610c4e094a71312f0f08033aa4a675e8d3831e1e6878c6916ae850b17936da7828090985a1be533af469c1930f343c6348b5742858bc9b6d3c140484c2d0dee8ed291e9aa082488652424809327129e5292d1141a80bf1a1193a572842ebaf4287d052e22822ba37d7ca02a7ee3ebd20b2430c101b247e0278238829be021e012b97a017c642a8e4b312107dd5ab128c82659723000ac3ab562e58f05012980e037df4fee7e2daeb65d4d9a3002b94535dfa6133004cf3e5d010d291090b58085010589981a7df3d40a525a22831f8c164e4e403ce9d8918551d81013a387844f9d7c642a8e4b312107dd5ab128c8265d7889002b0e7d63c1404a58340df6149cb8d9276cb496b44948c114a0e3df226401123d086438201026905debc1af11a190a3909202071d0902748d0ca484901038e5b)))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,r16⟩,⟨r17,⟨r18,r19⟩⟩⟩⟩⟩,⟨⟨⟨⟨r20,r21⟩,⟨r22,⟨r23,r24⟩⟩⟩,⟨⟨r25,r26⟩,⟨r27,⟨r28,r29⟩⟩⟩⟩,⟨⟨⟨r30,r31⟩,⟨r32,⟨r33,r34⟩⟩⟩,⟨⟨r35,r36⟩,⟨r37,⟨r38,r39⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r40,r41⟩,⟨r42,⟨r43,r44⟩⟩⟩,⟨⟨r45,r46⟩,⟨r47,⟨r48,r49⟩⟩⟩⟩,⟨⟨⟨r50,r51⟩,⟨r52,⟨r53,r54⟩⟩⟩,⟨⟨r55,r56⟩,⟨r57,⟨r58,r59⟩⟩⟩⟩⟩,⟨⟨⟨⟨r60,r61⟩,⟨r62,⟨r63,r64⟩⟩⟩,⟨⟨r65,r66⟩,⟨r67,⟨r68,r69⟩⟩⟩⟩,⟨⟨⟨r70,r71⟩,⟨r72,⟨r73,r74⟩⟩⟩,⟨⟨r75,⟨r76,r77⟩⟩,⟨r78,⟨r79,r80⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBch {zF zH zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zl zm zo zpi zth zv zy zyy zzd:ℤ} (st:uev ze zi zb zH)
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
 (r23:bZCT zpi za zi zm ze zh)
 (r24:bZD0 zpi zT)
 (r28:(zg≥0))
 (r30:((ze=1)→((zy=(if (zg>0) then 1 else 0))∧(zF=(if (zg1>0) then 1 else 0)))))
 (r33:(((zb=1)∧((za=0)∨(zm>0)))→((zm+1)≤(zk+(2*zi)))))
 (r38:bZLd zpi ze zR)
 (r44:bZGH zX zk zH za zR)
 (r45:bZGE zY zo zg zl za zR)
 (r46:bZHl zU zo zg zT za zR)
 (r47:bZNm zZz zo zg zyy za zR)
 (r48:bZBu zX zY)
 (r49:bZBh zU zZz zY)
 (r56:(zy=zF))
 (r60:(zyy=zzd))
 (r62:(((zR+zT)-((zR+zT)%2))≤zv))
 (r63:((zU%2)=0))
 (r64:((zZz=1)→(zX≤1)))
 :0≤(((((((((0+(1*zk))+((-1)*zd))+(2*zo))+(1*(za%2)))+(4*zi))+((-1)*zb))+(1*zyy))+((-2)*zT))+(2*zv)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let zmx3:ℤ:=(max (za+3*0) (zmx2))
  let zdq6:ℤ:=((zR+zT)/2)
  let zdq7:ℤ:=((zU)/2)
  let zdq8:ℤ:=((za)/2)
  exact uCnR (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zU) (x4:=zX) (x5:=zY) (x6:=zZz) (x7:=za) (x8:=zd) (x9:=zdq0) (x10:=zdq6) (x11:=zdq7) (x12:=zdq8) (x13:=zg) (x14:=zh) (x15:=zk) (x16:=zl) (x17:=zm) (x18:=zmx1) (x19:=zmx2) (x20:=zmx3) (x21:=zo) (x22:=zpi) (x23:=zth) (x24:=zv) (x25:=zy) (x26:=zyy) (x27:=zzd)
   om5
   om43
   om22
   om137
   om160
   om138
   om170
   om139
   om79
   om2
   om2
   om0
   (om27 r6)
   (om32 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om34 r11)
   (om49 r12)
   r13
   (om3 r14)
   r17
   (om9 r18)
   (om20 r18)
   (om141 r23)
   r28
   (om220 r38)
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om68 r47)
   (om53 r48)
   (om47 r48)
   (om11 r56)
   (om13 r56)
   (om11 r60)
   (om457 r62)
   (om57 r63)
   (om683 r64)
   (by clear * - no;omega)
   om8
   (by clear * -;omega)
   (by clear * -;omega)
   om307
   (by clear * -;omega)
   om252
   om559
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx3:ℤ:=(max (za+3*0) (zmx2))
  let zdq6:ℤ:=((zR+zT)/2)
  let zdq7:ℤ:=((zU)/2)
  let zdq8:ℤ:=((za)/2)
  exact uCnS (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zU) (x4:=zX) (x5:=zY) (x6:=zZz) (x7:=za) (x8:=zd) (x9:=zdq0) (x10:=zdq6) (x11:=zdq7) (x12:=zdq8) (x13:=zg) (x14:=zh) (x15:=zk) (x16:=zl) (x17:=zm) (x18:=zmx1) (x19:=zmx2) (x20:=zmx3) (x21:=zo) (x22:=zpi) (x23:=zth) (x24:=zv) (x25:=zy) (x26:=zyy) (x27:=zzd)
   om5
   om22
   om85
   om75
   om100
   om76
   om79
   om2
   om2
   (om27 r6)
   (om32 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om34 r11)
   (om49 r12)
   r13
   (om3 r14)
   r17
   (om9 r18)
   (om78 r23)
   r28
   (om64 r38)
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om68 r47)
   (om53 r48)
   (om47 r48)
   (om13 r56)
   (om11 r60)
   (om457 r62)
   (om57 r63)
   (om683 r64)
   (by clear * - no;omega)
   om307
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx3:ℤ:=(max (za+3*0) (zmx2))
  let zmx4:ℤ:=(if 0<zg then 1 else 0)
  let zdq6:ℤ:=((zR+zT)/2)
  let zdq7:ℤ:=((zU)/2)
  let zdq8:ℤ:=((za)/2)
  exact uCnT (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zU) (x4:=zX) (x5:=zY) (x6:=zZz) (x7:=za) (x8:=zd) (x9:=zdq0) (x10:=zdq6) (x11:=zdq7) (x12:=zdq8) (x13:=zg) (x14:=zh) (x15:=zk) (x16:=zl) (x17:=zm) (x18:=zmx1) (x19:=zmx2) (x20:=zmx3) (x21:=zmx4) (x22:=zo) (x23:=zpi) (x24:=zth) (x25:=zv) (x26:=zy) (x27:=zyy) (x28:=zzd)
   om5
   om22
   om85
   om88
   om75
   om103
   om100
   om76
   om45
   om79
   om2
   om2
   (om27 r6)
   (om32 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om34 r11)
   (om49 r12)
   r13
   (om3 r14)
   r17
   (om9 r18)
   (om20 r18)
   (om232 r23)
   (om78 r23)
   (om12 r24)
   r28
   (om118 r30)
   (om64 r38)
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om68 r47)
   (om55 r48)
   (om47 r48)
   (om171 r49)
   (om11 r56)
   (om13 r56)
   (om11 r60)
   (om457 r62)
   (om57 r63)
   (om683 r64)
   (by clear * - no;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om560
   (by clear * -;omega)
   om117
   (by clear * -;omega)
   om307
   (by clear * -;omega)
   om6
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx3:ℤ:=(max (za+3*1) (zmx2))
  let zmx4:ℤ:=(if 0<zg then 1 else 0)
  let zdq6:ℤ:=((zR+zT)/2)
  let zdq7:ℤ:=((zU)/2)
  let zdq8:ℤ:=((za)/2)
  exact uCnU (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zU) (x4:=zX) (x5:=zY) (x6:=za) (x7:=zd) (x8:=zdq0) (x9:=zdq6) (x10:=zdq7) (x11:=zdq8) (x12:=zg) (x13:=zh) (x14:=zk) (x15:=zl) (x16:=zm) (x17:=zmx1) (x18:=zmx2) (x19:=zmx3) (x20:=zmx4) (x21:=zo) (x22:=zpi) (x23:=zth) (x24:=zv) (x25:=zy) (x26:=zyy) (x27:=zzd)
   om5
   om41
   om43
   om22
   om70
   om80
   om62
   om97
   om89
   om63
   om42
   om79
   om2
   om2
   om0
   (om50 r6)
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
   (om65 r23)
   r28
   (om104 r30)
   (om64 r38)
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om21 r46)
   (om23 r46)
   (om53 r48)
   (om47 r48)
   (om11 r56)
   (om13 r56)
   (om11 r60)
   (om457 r62)
   (om57 r63)
   (by clear * - no;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om684
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om307
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx3:ℤ:=(max (za+3*1) (zmx2))
  let zmx4:ℤ:=(if 0<zg then 1 else 0)
  let zdq6:ℤ:=((zR+zT)/2)
  let zdq7:ℤ:=((zU)/2)
  let zdq8:ℤ:=((za)/2)
  exact uCnV (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zU) (x4:=zX) (x5:=zY) (x6:=zZz) (x7:=za) (x8:=zd) (x9:=zdq0) (x10:=zdq6) (x11:=zdq7) (x12:=zdq8) (x13:=zg) (x14:=zh) (x15:=zk) (x16:=zl) (x17:=zm) (x18:=zmx1) (x19:=zmx2) (x20:=zmx3) (x21:=zmx4) (x22:=zo) (x23:=zpi) (x24:=zth) (x25:=zv) (x26:=zy) (x27:=zyy) (x28:=zzd)
   om5
   om41
   om43
   om22
   om70
   om80
   om62
   om97
   om89
   om63
   om42
   om79
   om2
   om2
   om0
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
   (om65 r23)
   (om12 r24)
   r28
   (om104 r30)
   (om254 r33)
   (om64 r38)
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om21 r46)
   (om23 r46)
   (om68 r47)
   (om53 r48)
   (om47 r48)
   (om171 r49)
   (om11 r56)
   (om13 r56)
   (om11 r60)
   (om457 r62)
   (om57 r63)
   (by clear * - no;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om8
   om685
   om74
   om8
   om6
   om560
   om69
   om6
   om686
   om687
   om74
   (by clear * -;omega)
   om248
   (by clear * -;omega)
   (by clear * -;omega)
   om688
   om117
   om119
   om561
   om134
   om119
   (by clear * -;omega)
   om458
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om307
   (by clear * -;omega)
   (by clear * -;omega)

end ProximityPrize.SubmissionBinaryLower.uhf

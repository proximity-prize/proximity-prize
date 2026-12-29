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
private abbrev JA:=(uP 0x5548850a7)
private abbrev JB:=(uB7 0x10d02840c1026)
private abbrev JC:=(jU 3183117 0x75e664ca4e601d2b08)
private abbrev JD:=(d 41 (jU 3185163 0xe21672d0448cc10) JC)
private abbrev JE:=(jU 3183120 0x1c802232010001b1200)
private abbrev JF:=(uAA 0x91296063424460)
private abbrev JG:=(s 3 7 16 0x41c0a11232790a25864b8f640b7a)
private abbrev JH:=(s 4 7 7 0x134c102885210)
private abbrev JI:=(jU 3183116 0x1d99931f98092708)
private abbrev JJ:=(s 4 7 7 0x134b902885190)
private abbrev JK:=(jU 3183116 0x1d99931b98092308)
private theorem bk {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) -> False) (r:known c (follow g i true) -> False) (h:known c g):False :=
 (choose h i).elim l r
theorem uCkh {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ℤ}
 (r0:bZAz x17 x9)
 (r1:bZAg x18 x17 x23)
 (r2:bZGw x19 x17)
 (r3:bZEd x19 x17 x7 x14)
 (r4:bZCX x20 x7 x19)
 (r5:bZAf x4 x10)
 (r6:0<=1+(-1)*x5+x13+(-1)*x26+(-2)*x1+2*x11)
 (r7:bZAf x7 x12)
 (r8:0<=x7)
 (r9:0<=x14)
 (r10:bZE2 x7 x14 x21 x25)
 (r11:bZCB x7 x14 x21 x25)
 (r12:bZAy x23 x21 x13)
 (r13:0<=x17)
 (r14:bZE8 x9 x15)
 (r15:bZAt x16 x18)
 (r16:0<=x25)
 (r17:0<=x27)
 (r18:bZCa x21 x8 x0)
 (r19:bZAt x22 x20)
 (r20:0<=x13)
 (r21:0<=x2+x15)
 (r22:bZHR x22 x1)
 (r23:bZES x4 x15 x7 x1)
 (r24:bZDu x4 x15 x7 x1)
 (r25:bZCR x5 x21 x13 x16 x7 x1)
 (r26:bZBb x5 x21 x13 x16 x7 x1)
 (r27:bZBn x3 x21 x13 x2 x7 x1)
 (r28:bZB9 x6 x21 x13 x26 x7 x1)
 (r29:bZBs x4 x5)
 (r30:bZAE x5 x3 x6)
 (r31:bZAt x25 x0)
 (r32:bZBf x26 x27)
 (r33:0<=(-2)*x10+x5+x24)
 (r34:0<=x5+(-1)*x13+x26+2*x1+(-2)*x11+x24)
 (r35:0<=-1+(-1)*x15+x16+2*x8+(-1)*x21+x7+(-2)*x12+(-1)*x24)
 (r36:bZD2 x7 x12)
 (r37:bZV x1)
 (r38:bZF9 x7 x12 x21 x25)
 (r39:bZJw x5 x13 x4 x21 x16 x8)
 (r40:bZDZ x21 x8)
 (r41:(0<=-1+(-1)*x9+x4+(-1)*x10+x7+(-1)*x12+x1\/0<=x9+(-1)*x4+x10+(-1)*x7+x12+(-1)*x1))
 (r42:bZV x11)
 : False := by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
  (b 21 (b 10 (b 5 (b 2 jVZ6 (b 3 (l jVhy) (b 4 (l (o jVh0 (q jVh1))) (l jVQk)))) jVrZ) (b 15 (b 12 (b 11 (l (q jVh2)) jVQl) (b 13 jVQm (b 14 jVB2 jVQn))) (b 18 (b 16 jVQo (b 17 jVBv jVCR)) (b 19 jVQp (b 20 jVQq jVCA))))) (b 32 (b 26 (b 23 (b 22 (l jViM) (l (q (a jVFG jVBY)))) (b 24 jVOn (b 25 jVOo jVQr))) (b 29 (b 27 jVaO (b 28 jVQs jVQt)) (b 30 jVJQ (b 31 (l jVQN) jVL3)))) (b 37 (b 34 (b 33 jVL4 jVaP) (b 35 jVaQ (b 36 (l (q (a jVra jVp))) (l (o (q jVaM) (q jVaN)))))) (b 40 (b 38 jVL5 (b 39 (l (o (q (a (a jVaM jVx) jV9)) (q (a (a jVaN jVW) jVv)))) (l jVrb))) (b 41 (l (o (q jVTt) (q (a jVF6 jVA)))) (b 42 (l (o (q (a (a (a (a (a jVDq (v 4)) jVD) (v 7)) jVN) (v 1))) (q (a (a (a (a (a (v 9) jVY) jVB) jVF) jVI) jVe)))) jVCb))))))
  (d 36 (d 29 (d 1 (d 38 JA (d 39 JB (s 4 6 9 0x20454468852b61))) (d 39 JB (d 38 JA (d 40 (uP 0x414291632) JD)))) (d 38 JA (d 40 (uP 0x414291632) (d 39 JB (d 1 (d 30 (jU 3183117 0x877c2a1698910371) (d 4 (uDa 0x40848e0c081061b26324934) (d 3 (uEs 0x61ede119caec0808c211a700518) (s 3 6 17 0x20dc949a40a2094184cd209610)))) JD))))) (d 41 (d 1 (s 3 6 15 0x24c0828e349209519213210) (jU 5280144 0x2f37c99a635e6047079f1ef02c)) (d 1 (d 37 (d 3 (d 4 JE (uIW 0x61e635a310338c65f3900718)) (d 4 JE (uDl 0x2e3cc6b47286718c9eb30c0318))) (d 42 (jU 4262290 0x1f6b443c96b631128860c2b6528) (d 30 (s 4 6 12 0x95145049049149145e) (s 3 5 15 0x5110429094bd29432e8)))) JC)))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,⟨r16,r17⟩⟩,⟨r18,⟨r19,r20⟩⟩⟩⟩⟩,⟨⟨⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩,⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨r30,r31⟩⟩⟩⟩,⟨⟨⟨r32,r33⟩,⟨r34,⟨r35,r36⟩⟩⟩,⟨⟨r37,⟨r38,r39⟩⟩,⟨r40,⟨r41,r42⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCki {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ℤ}
 (r0:bZAz x17 x9)
 (r1:0<=x18)
 (r2:bZAg x18 x17 x23)
 (r3:bZBt x19 x17 x7 x14)
 (r4:bZCX x20 x7 x19)
 (r5:bZAf x4 x10)
 (r6:0<=1+(-1)*x5+x13+(-1)*x26+(-2)*x1+2*x11)
 (r7:bZAf x7 x12)
 (r8:0<=x7)
 (r9:0<=x14)
 (r10:bZCB x7 x14 x21 x25)
 (r11:bZAy x23 x21 x13)
 (r12:0<=x17)
 (r13:bZE8 x9 x15)
 (r14:bZAt x16 x18)
 (r15:0<=x25)
 (r16:0<=x27)
 (r17:bZCa x21 x8 x0)
 (r18:bZAt x22 x20)
 (r19:0<=x13)
 (r20:0<=x2+x15)
 (r21:0<=x22+4*x1)
 (r22:bZES x4 x15 x7 x1)
 (r23:bZDu x4 x15 x7 x1)
 (r24:bZCR x5 x21 x13 x16 x7 x1)
 (r25:bZBb x5 x21 x13 x16 x7 x1)
 (r26:bZBn x3 x21 x13 x2 x7 x1)
 (r27:bZB9 x6 x21 x13 x26 x7 x1)
 (r28:bZBs x4 x5)
 (r29:bZAE x5 x3 x6)
 (r30:bZAt x25 x0)
 (r31:bZBf x26 x27)
 (r32:0<=(-2)*x10+x5+x24)
 (r33:0<=x5+(-1)*x13+x26+2*x1+(-2)*x11+x24)
 (r34:0<=-1+(-1)*x15+x16+2*x8+(-1)*x21+x7+(-2)*x12+(-1)*x24)
 (r35:bZV x12)
 (r36:bZV x10)
 (r37:bZHS x11 x12 x25)
 (r38:bZV x8)
 (r39:(0<=-1+x7+(-2)*x12+(-1)*x21\/0<=(-1)*x7+2*x12+x21))
 (r40:bZJw x5 x13 x4 x21 x16 x8)
 (r41:bZIb x4 x10 x15 x1)
 (r42:bZHS x10 x12 x1)
 : False := by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
  (b 21 (b 10 (b 5 (efF jVQi jVBo (l jVhx) (l jVZ7) (l jVQk)) jVrZ) (b 15 (b 12 (b 11 jVQl jVQm) (b 13 jVB2 (b 14 jVQn jVQo))) (b 18 (b 16 jVBv (b 17 jVCR jVQp)) (b 19 jVQq (b 20 jVCA (l jViM)))))) (b 32 (b 26 (b 23 (b 22 jVTl jVOn) (b 24 jVOo (b 25 jVQr jVaO))) (b 29 (b 27 jVQs (b 28 jVQt jVJQ)) (b 30 (l jVQN) (b 31 jVL3 jVL4)))) (b 37 (b 34 (b 33 jVaP jVaQ) (b 35 (l (q (a jVra jVp))) (b 36 jVDM jVFT))) (b 40 (b 38 (l (o (q (a (a jVDn jVN) jV9)) (q (a (a jVG jVI) jVv)))) (b 39 (l (o (q jVCp) (q (v 8)))) (l (o (q (a jVaJ jVx)) (q (a jVaI jVW)))))) (b 41 (l jVrb) (b 42 (l (o (q (a (a (a jVIq jVD) jVo) (v 1))) (q (a (a (a jVY jVB) jVM) jVe)))) (l (o (q (a (a jVEX jVN) jVe)) (q (a (a jVB jVI) (v 1)))))))))))
  (d 35 (uD 0x169027) (d 2 (d 36 (d 28 (d 38 (jU 3150351 0x388850cc4842401223d28) (d 39 (s 4 6 8 0xc2291c590467) (d 41 JF (d 40 (s 4 6 8 0x9514d341f455) JG)))) (uD 0x11db25)) (d 37 (s 3 7 12 0x824d31740e09881261192) (d 40 (s 4 6 7 0x2541841f416) (d 41 JF (d 29 (s 3 8 18 0x1094100909504a487251484151402b10162a) (d 39 (s 3 5 15 0x42746298a421284b128) (d 4 (d 28 (uNl 0x22f1e21e632f3133214b15907cd213f16b0) (s 3 8 20 0x528130585a804050416b3a388240585d19394158)) (d 28 JG (d 3 (jU 4264339 0x7cfb1a799cbec080fb0f37c00cbc) (jU 4264341 0x1f3ec69e61197d0521f61a494d08cb4)))))))))) (d 42 (d 38 (jU 4264338 0x7d85ab54e526a84484109cae8c4) (s 3 8 16 0xc312140f32310b311808095962181830)) (uFI 0x8e850a42e8501042608a0))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,⟨r16,r17⟩⟩,⟨r18,⟨r19,r20⟩⟩⟩⟩⟩,⟨⟨⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩,⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨r30,r31⟩⟩⟩⟩,⟨⟨⟨r32,r33⟩,⟨r34,⟨r35,r36⟩⟩⟩,⟨⟨r37,⟨r38,r39⟩⟩,⟨r40,⟨r41,r42⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCkj {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28:ℤ}
 (r0:bZAz x17 x9)
 (r1:bZAg x18 x17 x24)
 (r2:bZGG x19 x17 x7 x14)
 (r3:bZBt x19 x17 x7 x14)
 (r4:bZBf x20 x7)
 (r5:bZCX x20 x7 x19)
 (r6:bZDS x13 x21)
 (r7:bZAf x4 x10)
 (r8:0<=1+(-1)*x5+x13+(-1)*x27+(-2)*x1+2*x11)
 (r9:bZAf x7 x12)
 (r10:0<=x14)
 (r11:bZE2 x7 x14 x22 x26)
 (r12:bZCB x7 x14 x22 x26)
 (r13:bZAy x24 x22 x13)
 (r14:0<=x17)
 (r15:bZE8 x9 x15)
 (r16:bZAt x16 x18)
 (r17:0<=x26)
 (r18:0<=x28)
 (r19:bZCa x22 x8 x0)
 (r20:bZAt x23 x20)
 (r21:0<=x13)
 (r22:bZBf x26 x21)
 (r23:0<=x2+x15)
 (r24:0<=x23+4*x1)
 (r25:bZJv x4 x15 x7 x1)
 (r26:bZKA x4 x15 x7 x1)
 (r27:bZCR x5 x22 x13 x16 x7 x1)
 (r28:bZBb x5 x22 x13 x16 x7 x1)
 (r29:bZBn x3 x22 x13 x2 x7 x1)
 (r30:bZB9 x6 x22 x13 x27 x7 x1)
 (r31:bZBs x4 x5)
 (r32:bZAE x5 x3 x6)
 (r33:bZAt x26 x0)
 (r34:bZBf x27 x28)
 (r35:0<=(-2)*x10+x5+x25)
 (r36:0<=x5+(-1)*x13+x27+2*x1+(-2)*x11+x25)
 (r37:0<=-1+(-1)*x15+x16+2*x8+(-1)*x22+x7+(-2)*x12+(-1)*x25)
 (r38:(0<=1+(-1)*x1+(-1)*x11+(-1)*x4+(-1)*x7\/0<=-2+x1+x11+x4+x7))
 (r39:bZAN x12)
 (r40:bZV x4)
 (r41:bZF9 x7 x12 x22 x26)
 (r42:(0<=-1+(-1)*x20+x7+(-1)*x12+(-2)*x1\/0<=x20+(-1)*x7+x12+2*x1))
 (r43:(0<=1+x5+(-1)*x13+(-1)*x4+x15+(-1)*x8\/0<=-2+(-1)*x5+x13+x4+(-1)*x15+x8))
 (r44:(0<=-2+x4+(-1)*x10+(-1)*x15+(-1)*x22+x8+x7+(-1)*x12\/0<=1+(-1)*x4+x10+x15+x22+(-1)*x8+(-1)*x7+x12))
 : False := by
 exact Gap74.uci (jYJ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28)
  (eft jVQi jVh4 (l jVhz) (l jVZ7) (l (q (a jVS jVF))) (l jVQk) (l (o jVJx jVLd)) jVTs (l (q (a (a (a (a jVG4 jVL) jVm) jVBs) jVAH))) jVOm jVCJ (l (q jVh5)) (l (q jVh6)) (l jVh7) jVB2 jVQn jVQo jVCT jVC4 (l (q jVh8)) jVOp jVCA (l (q (a jVV jVx))) (l jViM) (l jViA) (l (q (a jVrM jVBY))) (l (q (a jVrN jVCO))) (l (q jViB)) (l (q (a (a (a (a (a jVAv jVO) jVAT) jVr) jVAh) jVCO))) (l jViC) (l jVrP) jVJQ (l jVQN) jVTo jVQS (l (q (a (a jVAA (v 5)) jVv))) (l (q (a (a (a (a (a (v 5) jVk) jVX) jVBR) jVAD) jVv))) (l (q (a (a (a (a (a (a jVFp jVc) jVAE) jVb) (v 7)) jVAP) jV9))) (l (o (q (a (a (a jVZ0 jVJ) jVY) jVF)) (q (a (a (a (a jVAc (v 1)) jVG) (v 4)) (v 7))))) jVIa jVL9 (l (o (q (a (a jVaM jVb) jVs)) (q (a (a jVaN jVO) jVV)))) (l (o (q (a (a (a jVGU (v 7)) jVN) jVBs)) (q (a (a (a jVS jVF) jVI) jVBR)))) (l (o (q (a (a (a (a (a (k 1) (v 5)) jVk) jVY) jVM) jVA)) (q (a (a (a (a (a jVAc jVE) jVL) (v 4)) jVo) (v 8))))) (l (o (q (a (a (a (a (a (a jVaR jVD) jVo) jVb) (v 8)) (v 7)) jVN)) (q (a (a (a (a (a (a jVJa jVB) jVM) jVO) jVA) jVF) jVI)))))
  (d 32 (s 3 5 15 0x4630942499c628646c8) (d 6 (d 1 (d 38 (d 39 (jU 4196758 0x18ca6a528ccccd52d4a50a952e1296454) (d 3 (jU 4262294 0x63d10ee879bcd2eb8b98340e28366201a) (d 40 (d 41 (uP 0x574885029) (d 5 (d 42 (uP 0x5146a9224) (d 43 (s 4 6 7 0x2541749f418) (d 44 (s 3 6 11 0x2141758e4d8791518) (d 31 (jU 3181071 0x3a5c38e0e8e3221c0e83) (uO 0xa3f))))) (d 42 (uP 0x5146a9224) (d 44 (s 3 7 15 0x1048274c4458846d0c094264d30) (d 31 (uIA 0xa44883820a3410c0c30aa36248692c20f11) (uO 0xa3f)))))) (jU 4262293 0x924c0c12168e5824e331830690098c)))) (d 5 (s 3 6 22 0x8204104208618494d0810858721410518) (d 3 (s 3 6 21 0x2182082186240b220821c148608092b0) (s 2 6 24 0x82041181145924f3219086c422141034d218)))) (s 3 5 15 0x4634536304610b8d518)) (d 1 (d 43 (s 4 6 7 0x2541749f418) (s 4 6 12 0xa554134924105d4410)) (s 3 5 16 0x8c68a54a48c217185118))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,⟨r6,r7⟩⟩,⟨r8,⟨r9,r10⟩⟩⟩⟩,⟨⟨⟨r11,r12⟩,⟨r13,⟨r14,r15⟩⟩⟩,⟨⟨r16,⟨r17,r18⟩⟩,⟨r19,⟨r20,r21⟩⟩⟩⟩⟩,⟨⟨⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩,⟨⟨r27,⟨r28,r29⟩⟩,⟨r30,⟨r31,r32⟩⟩⟩⟩,⟨⟨⟨r33,⟨r34,r35⟩⟩,⟨r36,⟨r37,r38⟩⟩⟩,⟨⟨r39,⟨r40,r41⟩⟩,⟨r42,⟨r43,r44⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCkk {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ℤ}
 (r0:bZAz x17 x9)
 (r1:bZAg x18 x17 x23)
 (r2:bZGF x19 x17 x7 x14)
 (r3:bZBa x19 x17 x7 x14)
 (r4:bZDH x20 x7 x19)
 (r5:bZAf x4 x10)
 (r6:0<=1+(-1)*x5+x13+(-1)*x26+(-2)*x1+2*x11)
 (r7:bZAf x7 x12)
 (r8:0<=x7)
 (r9:0<=1+x14)
 (r10:bZCB x7 x14 x21 x25)
 (r11:bZAy x23 x21 x13)
 (r12:0<=x17)
 (r13:bZIQ x9 x15)
 (r14:bZIx x16 x18)
 (r15:0<=x25)
 (r16:0<=x27)
 (r17:bZCa x21 x8 x0)
 (r18:bZAt x22 x20)
 (r19:0<=x13)
 (r20:0<=3+x2+x15)
 (r21:0<=x22+4*x1)
 (r22:bZES x4 x15 x7 x1)
 (r23:bZDu x4 x15 x7 x1)
 (r24:bZCR x5 x21 x13 x16 x7 x1)
 (r25:bZBb x5 x21 x13 x16 x7 x1)
 (r26:bZBn x3 x21 x13 x2 x7 x1)
 (r27:bZB9 x6 x21 x13 x26 x7 x1)
 (r28:bZBs x4 x5)
 (r29:bZAE x5 x3 x6)
 (r30:bZAt x25 x0)
 (r31:bZBf x26 x27)
 (r32:0<=(-2)*x10+x5+x24)
 (r33:0<=x5+(-1)*x13+x26+2*x1+(-2)*x11+x24)
 (r34:0<=-6+(-1)*x15+x16+2*x8+(-1)*x21+x7+(-2)*x12+(-1)*x24)
 (r35:bZV x12)
 (r36:(0<=1+x1+x10+x12\/0<=-2+(-1)*x1+(-1)*x10+(-1)*x12))
 (r37:bZDy x11)
 : False := by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
  (b 19 (b 9 (b 4 (b 2 jVZ6 (b 3 (l (q jVrY)) jViG)) (b 6 (b 5 jViH jVTs) (b 7 jViL (b 8 jVOm jVLh)))) (b 14 (b 11 (b 10 (l (q jVL8)) jVQl) (b 12 jVQm (b 13 jVB2 (l jViI)))) (b 16 (b 15 (l jViJ) jVBv) (b 17 jVCR (b 18 jVQp jVQq))))) (b 28 (b 23 (b 21 (b 20 jVCA (l (q (a jVZJ jVM)))) (b 22 jVTl jVOn)) (b 25 (b 24 jVOo jVQr) (b 26 jVaO (b 27 jVQs jVQt)))) (b 33 (b 30 (b 29 jVJQ (l jVQN)) (b 31 jVL3 (b 32 jVL4 jVaP))) (b 35 (b 34 jVaQ (l (q (a jVrc jVp)))) (b 36 jVDM (b 37 (l (o jVrd jVre)) (l jViN)))))))
  (d 29 (d 36 (s 4 6 10 0x85145049051245f) JH) (d 35 (uD 0x169027) (d 4 (d 36 (d 37 (d 28 (jU 3182997 0x7661c8721d9120870404098f0) (s 2 7 22 0x1110230083030c488d346084208148112084d84)) (jU 4264337 0x1eacc6b19ce78819ce34c41f8)) JH) (d 36 (d 37 (d 28 (d 1 (s 3 6 18 0x431658219cd06d960842b20a329) JI) (d 1 (d 3 (s 2 6 23 0x2271d41d2c814611c41891a19cb44204918) (s 2 6 23 0x229254256c834e324420b1a11193530db18)) JI)) (d 3 (jU 4264464 0x7af31ac6738f10339d18058) (s 2 6 19 0x216104904514c6111450285184190))) JH))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,⟨r12,r13⟩⟩⟩,⟨⟨r14,r15⟩,⟨r16,⟨r17,r18⟩⟩⟩⟩⟩,⟨⟨⟨⟨r19,r20⟩,⟨r21,r22⟩⟩,⟨⟨r23,r24⟩,⟨r25,⟨r26,r27⟩⟩⟩⟩,⟨⟨⟨r28,r29⟩,⟨r30,⟨r31,r32⟩⟩⟩,⟨⟨r33,r34⟩,⟨r35,⟨r36,r37⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCkl {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ℤ}
 (r0:bZAz x17 x9)
 (r1:bZAg x18 x17 x23)
 (r2:bZBa x19 x17 x7 x14)
 (r3:bZDH x20 x7 x19)
 (r4:bZAf x4 x10)
 (r5:0<=1+(-1)*x5+x13+(-1)*x26+(-2)*x1+2*x11)
 (r6:bZAf x7 x12)
 (r7:0<=x7)
 (r8:0<=1+x14)
 (r9:bZCB x7 x14 x21 x25)
 (r10:bZAy x23 x21 x13)
 (r11:0<=x17)
 (r12:bZIQ x9 x15)
 (r13:bZIx x16 x18)
 (r14:0<=x25)
 (r15:0<=x27)
 (r16:bZCa x21 x8 x0)
 (r17:bZAt x22 x20)
 (r18:0<=3+x2+x15)
 (r19:0<=x22+4*x1)
 (r20:bZES x4 x15 x7 x1)
 (r21:bZDu x4 x15 x7 x1)
 (r22:bZCR x5 x21 x13 x16 x7 x1)
 (r23:bZBb x5 x21 x13 x16 x7 x1)
 (r24:bZBn x3 x21 x13 x2 x7 x1)
 (r25:bZB9 x6 x21 x13 x26 x7 x1)
 (r26:bZBs x4 x5)
 (r27:bZAE x5 x3 x6)
 (r28:bZAt x25 x0)
 (r29:bZBf x26 x27)
 (r30:0<=(-2)*x10+x5+x24)
 (r31:0<=x5+(-1)*x13+x26+2*x1+(-2)*x11+x24)
 (r32:0<=-6+(-1)*x15+x16+2*x8+(-1)*x21+x7+(-2)*x12+(-1)*x24)
 (r33:bZV x12)
 (r34:(0<=1+x1+x10+x12\/0<=-2+(-1)*x1+(-1)*x10+(-1)*x12))
 (r35:bZDy x11)
 : False := by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
  (b 18 (b 9 (b 4 (b 2 jVZ6 (b 3 jViG jViH)) (b 6 (b 5 jVTs jViL) (b 7 jVOm (b 8 jVLh (l (q jVL8)))))) (b 13 (b 11 (b 10 jVQl jVQm) (b 12 jVB2 (l jViI))) (b 15 (b 14 (l jViJ) jVBv) (b 16 jVCR (b 17 jVQp jVQq))))) (b 27 (b 22 (b 20 (b 19 (l (q (a jVZJ jVM))) jVTl) (b 21 jVOn jVOo)) (b 24 (b 23 jVQr jVaO) (b 25 jVQs (b 26 jVQt jVJQ)))) (b 31 (b 29 (b 28 (l jVQN) jVL3) (b 30 jVL4 jVaP)) (b 33 (b 32 jVaQ (l (q (a jVrc jVp)))) (b 34 jVDM (b 35 (l (o jVrd jVre)) (l jViN)))))))
  (d 27 (d 34 (s 4 6 10 0x85145049051145e) JJ) (d 33 (uD 0x165026) (d 34 (d 26 (d 1 (jU 3183117 0x1d999931398802780) JK) (d 1 (d 35 (d 3 (s 2 6 20 0x88c35035b20d34c31021710531d355) (d 2 (s 2 7 23 0x109e3d40f4d901a3463c40d26321025e5d1832630) (s 2 6 23 0x229254256c834d324420b1a11193530cb18))) (d 3 (jU 4264337 0x3d598d6339cf08339c698858) (d 2 (jU 4264464 0x7af31ac6738f08339d18038) (s 2 6 19 0x216104904514c5111450285184150)))) JK)) JJ)))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,r12⟩⟩,⟨⟨r13,r14⟩,⟨r15,⟨r16,r17⟩⟩⟩⟩⟩,⟨⟨⟨⟨r18,r19⟩,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩⟩,⟨⟨⟨r27,r28⟩,⟨r29,r30⟩⟩,⟨⟨r31,r32⟩,⟨r33,⟨r34,r35⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBcL {zF zH zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zl zm zo zpi zth zv zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:bZMf za zh zo zy)
 (r8:bZLj zth zo zg)
 (r9:(zm>=0))
 (r11:bZGL zm zi zk)
 (r12:bZGV zl zm zth zi)
 (r13:(zy>=0))
 (r17:(zzd>=0))
 (r18:bZPj zo zd zF)
 (r23:bZCT zpi za zi zm ze zh)
 (r28:(zg>=0))
 (r30:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))
 (r37:bZMG zT zk zi)
 (r38:bZLd zpi ze zR)
 (r44:bZGH zX zk zH za zR)
 (r45:bZGE zY zo zg zl za zR)
 (r46:bZHl zU zo zg zT za zR)
 (r47:bZNm zZz zo zg zyy za zR)
 (r48:bZBu zX zY)
 (r49:bZBh zU zZz zY)
 (r56:(zy=zF))
 (r60:(zyy=zzd))
 (r68:(((((zX+(2*zR))-(zX%2))-zY)-(2*zR))<=zv))
 (r69:((-(((zY-(zg-zyy))+(2*zR))%2))<=zv))
 :0<=(((((((0+(1*zk))+((-1)*zl))+((-2)*zd))+(1*zo))+((-1)*(za%2)))+(5*zi))+(1*zv)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 .let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let zmx3:ℤ:=(max (za+3*0) (zmx2))
  let zdq6:ℤ:=((zX)/2)
  let zdq7:ℤ:=((zY-zg+zyy+2*zR)/2)
  let zdq8:ℤ:=((za)/2)
  exact uCkh (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zU) (x4:=zX) (x5:=zY) (x6:=zZz) (x7:=za) (x8:=zd) (x9:=zdq0) (x10:=zdq6) (x11:=zdq7) (x12:=zdq8) (x13:=zg) (x14:=zh) (x15:=zk) (x16:=zl) (x17:=zm) (x18:=zmx1) (x19:=zmx2) (x20:=zmx3) (x21:=zo) (x22:=zpi) (x23:=zth) (x24:=zv) (x25:=zy) (x26:=zyy) (x27:=zzd)
   om5
   om22
   om137
   om138
   om139
   om0
   om459
   om0
   r5
   (om27 r6)
   (om32 r7)
   (om7 r7)
   (om4 r8)
   r9
   (om34 r11)
   (om49 r12)
   r13
   r17
   (om9 r18)
   (om141 r23)
   r28
   (om61 r37)
   (om220 r38)
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om19 r47)
   (om53 r48)
   (om29 r49)
   (om13 r56)
   (om11 r60)
   (om460 r68)
   (om461 r69)
   (by clear * - no;omega)
   om338
   om8
   om458
   (by clear * -;omega)
   om384
   (by clear * -;omega)
   (by clear * -;omega)
 .let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx3:ℤ:=(max (za+3*0) (zmx2))
  let zdq6:ℤ:=((zX)/2)
  let zdq7:ℤ:=((zY-zg+zyy+2*zR)/2)
  let zdq8:ℤ:=((za)/2)
  exact uCki (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zU) (x4:=zX) (x5:=zY) (x6:=zZz) (x7:=za) (x8:=zd) (x9:=zdq0) (x10:=zdq6) (x11:=zdq7) (x12:=zdq8) (x13:=zg) (x14:=zh) (x15:=zk) (x16:=zl) (x17:=zm) (x18:=zmx1) (x19:=zmx2) (x20:=zmx3) (x21:=zo) (x22:=zpi) (x23:=zth) (x24:=zv) (x25:=zy) (x26:=zyy) (x27:=zzd)
   om5
   om41
   om22
   om75
   om76
   om0
   om459
   om0
   r5
   (om27 r6)
   (om7 r7)
   (om4 r8)
   r9
   (om34 r11)
   (om49 r12)
   r13
   r17
   (om9 r18)
   (om78 r23)
   r28
   (om61 r37)
   (om64 r38)
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om19 r47)
   (om53 r48)
   (om29 r49)
   (om13 r56)
   (om11 r60)
   (om460 r68)
   (om461 r69)
   (by clear * - no;omega)
   om6
   om6
   (by clear * -;omega)
   om8
   (by clear * -;omega)
   (by clear * -;omega)
   om689
   (by clear * -;omega)
 .let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx3:ℤ:=(max (za+3*0) (zmx2))
  let zmx4:ℤ:=(if 0<zg then 1 else 0)
  let zdq6:ℤ:=((zX)/2)
  let zdq7:ℤ:=((zY-zg+zyy+2*zR)/2)
  let zdq8:ℤ:=((za)/2)
  exact uCkj (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zU) (x4:=zX) (x5:=zY) (x6:=zZz) (x7:=za) (x8:=zd) (x9:=zdq0) (x10:=zdq6) (x11:=zdq7) (x12:=zdq8) (x13:=zg) (x14:=zh) (x15:=zk) (x16:=zl) (x17:=zm) (x18:=zmx1) (x19:=zmx2) (x20:=zmx3) (x21:=zmx4) (x22:=zo) (x23:=zpi) (x24:=zth) (x25:=zv) (x26:=zy) (x27:=zyy) (x28:=zzd)
   om5
   om22
   om88
   om75
   om103
   om76
   om45
   om0
   om459
   om0
   (om27 r6)
   (om32 r7)
   (om7 r7)
   (om4 r8)
   r9
   (om34 r11)
   (om49 r12)
   r13
   r17
   (om9 r18)
   (om78 r23)
   r28
   (om118 r30)
   (om61 r37)
   (om64 r38)
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om19 r47)
   (om53 r48)
   (om29 r49)
   (om13 r56)
   (om11 r60)
   (om460 r68)
   (om461 r69)
   (by clear * - no;omega)
   (by clear * -;omega)
   om148
   om8
   om458
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
 .let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx3:ℤ:=(max (za+3*1) (zmx2))
  let zdq6:ℤ:=((zX)/2)
  let zdq7:ℤ:=((zY-zg+zyy+2*zR)/2)
  let zdq8:ℤ:=((za)/2)
  exact uCkk (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zU) (x4:=zX) (x5:=zY) (x6:=zZz) (x7:=za) (x8:=zd) (x9:=zdq0) (x10:=zdq6) (x11:=zdq7) (x12:=zdq8) (x13:=zg) (x14:=zh) (x15:=zk) (x16:=zl) (x17:=zm) (x18:=zmx1) (x19:=zmx2) (x20:=zmx3) (x21:=zo) (x22:=zpi) (x23:=zth) (x24:=zv) (x25:=zy) (x26:=zyy) (x27:=zzd)
   om5
   om22
   om80
   om62
   om63
   om0
   om459
   om0
   r5
   (om50 r6)
   (om7 r7)
   (om4 r8)
   r9
   (om59 r11)
   (om90 r12)
   r13
   r17
   (om9 r18)
   (om65 r23)
   r28
   (om112 r37)
   (om64 r38)
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om19 r47)
   (om53 r48)
   (om29 r49)
   (om13 r56)
   (om11 r60)
   (om460 r68)
   (om461 r69)
   (by clear * - no;omega)
   om6
   (by clear * -;omega)
   (by clear * -;omega)
 .let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx3:ℤ:=(max (za+3*1) (zmx2))
  let zdq6:ℤ:=((zX)/2)
  let zdq7:ℤ:=((zY-zg+zyy+2*zR)/2)
  let zdq8:ℤ:=((za)/2)
  exact uCkl (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zU) (x4:=zX) (x5:=zY) (x6:=zZz) (x7:=za) (x8:=zd) (x9:=zdq0) (x10:=zdq6) (x11:=zdq7) (x12:=zdq8) (x13:=zg) (x14:=zh) (x15:=zk) (x16:=zl) (x17:=zm) (x18:=zmx1) (x19:=zmx2) (x20:=zmx3) (x21:=zo) (x22:=zpi) (x23:=zth) (x24:=zv) (x25:=zy) (x26:=zyy) (x27:=zzd)
   om5
   om22
   om62
   om63
   om0
   om459
   om0
   r5
   (om50 r6)
   (om7 r7)
   (om4 r8)
   r9
   (om59 r11)
   (om90 r12)
   r13
   r17
   (om9 r18)
   (om65 r23)
   (om112 r37)
   (om64 r38)
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om19 r47)
   (om53 r48)
   (om29 r49)
   (om13 r56)
   (om11 r60)
   (om460 r68)
   (om461 r69)
   (by clear * - no;omega)
   om6
   (by clear * -;omega)
   (by clear * -;omega)
end ProximityPrize.SubmissionBinaryLower.uhf

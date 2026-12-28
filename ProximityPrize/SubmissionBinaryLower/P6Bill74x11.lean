import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.P6Local74
set_option Elab.async false
set_option linter.all false
local infixr:15 " & " => And.intro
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
private abbrev JA:=uP 0x5548850a7
private abbrev JB:=uB7 0x10d02840c1026
private abbrev JC:=jU 3183117 0x75e664ca4e601d2b08
private abbrev JD:=d 41 (jU 3185163 0xe21672d0448cc10) JC
private abbrev JE:=jU 3183120 0x1c802232010001b1200
private abbrev JF:=uAA 0x91296063424460
private abbrev JG:=s 3 7 16 0x41c0a11232790a25864b8f640b7a
private abbrev JH:=s 4 7 7 0x134c102885210
private abbrev JI:=jU 3183116 0x1d99931f98092708
private abbrev JJ:=s 4 7 7 0x134b902885190
private abbrev JK:=jU 3183116 0x1d99931b98092308
private theorem bk {c:Context} {g:Store} (i:Nat)(l:known c (follow g i false)->False)(r:known c (follow g i true)->False)(h:known c g):False:=
 (choose h i).elim l r
theorem qPI (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ℤ)
 (r0:x92 x17 x9)(r1:x_z x18 x17 x23)(r2:x_w x19 x17)(r3:J8u x19 x17 x7 x14)(r4:J54 x20 x7 x19)(r5:xb9 x4 x10)(r6:0<=1+(-1)*x5+x13+(-1)*x26+(-2)*x1+2*x11)(r7:xb9 x7 x12)(r8:0<=x7)(r9:0<=x14)(r10:J4n x7 x14 x21 x25)(r11:xAz x7 x14 x21 x25)(r12:xcJ x23 x21 x13)(r13:0<=x17)(r14:x_s x9 x15)(a7:x85 x16 x18)(r16:0<=x25)(ab:0<=x27)(r18:xvq x21 x8 x0)(ak:x85 x22 x20)(r20:0<=x13)(r21:0<=x2+x15)(ap:xKG x22 x1)(r23:J4q x4 x15 x7 x1)(r24:J4K x4 x15 x7 x1)(r25:x_v x5 x21 x13 x16 x7 x1)(r26:x_u x5 x21 x13 x16 x7 x1)(r27:xKI x3 x21 x13 x2 x7 x1)(r28:xKF x6 x21 x13 x26 x7 x1)(r29:x_o x4 x5)(a9:xgy x5 x3 x6)(r31:x85 x25 x0)(am:x9g x26 x27)(r33:0<=(-2)*x10+x5+x24)(al:0<=x5+(-1)*x13+x26+2*x1+(-2)*x11+x24)(r35:0<= -1+(-1)*x15+x16+2*x8+(-1)*x21+x7+(-2)*x12+(-1)*x24)(ai:J7c x7 x12)(ao:bZV x1)(aq:Jau x7 x12 x21 x25)(aj:Jew x5 x13 x4 x21 x16 x8)(r40:J7i x21 x8)(r41:(0<= -1+(-1)*x9+x4+(-1)*x10+x7+(-1)*x12+x1\/0<=x9+(-1)*x4+x10+(-1)*x7+x12+(-1)*x1))(a8:bZV x11)
 : False:=by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
  (b 21 (b 10 (b 5 (b 2 yKp (b 3 (l yVO) (b 4 (l (o yVP (q yVQ))) (l yKl)))) yW6) (b 15 (b 12 (b 11 (l (q Vww)) yBQ) (b 13 yBR (b 14 Jhc yKn))) (b 18 (b 16 yKo (b 17 Jhp JjN)) (b 19 yBS (b 20 yBT Jng))))) (b 32 (b 26 (b 23 (b 22 (l yKE) (l (q (a Jl4 JhM)))) (b 24 yBU (b 25 yBV yBW))) (b 29 (b 27 yC6 (b 28 yBX yBY)) (b 30 JYl (b 31 (l ywa) JYO)))) (b 37 (b 34 (b 33 JYP yC7) (b 35 yC8 (b 36 (l (q (a yW7 jVp))) (l (o (q yKB) (q yKC)))))) (b 40 (b 38 JPW (b 39 (l (o (q (a (a yKB jVx) jV9)) (q (a (a yKC jVW) jVv)))) (l yW8))) (b 41 (l (o (q yC9) (q (a Jp6 jVA)))) (b 42 (l (o (q (a (a (a (a (a JlA (v 4)) jVD) (v 7)) jVN) (v 1))) (q (a (a (a (a (a (v 9) jVY) jVB) jVF) jVI) jVe)))) JhY))))))
  (d 36 (d 29 (d 1 (d 38 JA (d 39 JB (s 4 6 9 0x20454468852b61))) (d 39 JB (d 38 JA (d 40 (uP 0x414291632) JD)))) (d 38 JA (d 40 (uP 0x414291632) (d 39 JB (d 1 (d 30 (jU 3183117 0x877c2a1698910371) (d 4 (uDa 0x40848e0c081061b26324934) (d 3 (uEs 0x61ede119caec0808c211a700518) (s 3 6 17 0x20dc949a40a2094184cd209610)))) JD))))) (d 41 (d 1 (s 3 6 15 0x24c0828e349209519213210) (jU 5280144 0x2f37c99a635e6047079f1ef02c)) (d 1 (d 37 (d 3 (d 4 JE (uIW 0x61e635a310338c65f3900718)) (d 4 JE (uDl 0x2e3cc6b47286718c9eb30c0318))) (d 42 (jU 4262290 0x1f6b443c96b631128860c2b6528) (d 30 (s 4 6 12 0x95145049049149145e) (s 3 5 15 0x5110429094bd29432e8)))) JC)))
  (((((r0&r1)&r2&r3&r4)&(r5&r6)&r7&r8&r9)&((r10&r11)&r12&r13&r14)&(a7&r16&ab)&r18&ak&r20)&(((r21&ap)&r23&r24&r25)&(r26&r27&r28)&r29&a9&r31)&((am&r33)&al&r35&ai)&(ao&aq&aj)&r40&r41&a8) (by decide +kernel)
theorem qPJ (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ℤ)
 (r0:x92 x17 x9)(r1:0<=x18)(r2:x_z x18 x17 x23)(r3:J6d x19 x17 x7 x14)(r4:J54 x20 x7 x19)(r5:xb9 x4 x10)(r6:0<=1+(-1)*x5+x13+(-1)*x26+(-2)*x1+2*x11)(r7:xb9 x7 x12)(r8:0<=x7)(r9:0<=x14)(r10:xAz x7 x14 x21 x25)(r11:xcJ x23 x21 x13)(r12:0<=x17)(r13:x_s x9 x15)(r14:x85 x16 x18)(a7:0<=x25)(r16:0<=x27)(ab:xvq x21 x8 x0)(r18:x85 x22 x20)(ak:0<=x13)(r20:0<=x2+x15)(r21:0<=x22+4*x1)(ap:J4q x4 x15 x7 x1)(r23:J4K x4 x15 x7 x1)(r24:x_v x5 x21 x13 x16 x7 x1)(r25:x_u x5 x21 x13 x16 x7 x1)(r26:xKI x3 x21 x13 x2 x7 x1)(r27:xKF x6 x21 x13 x26 x7 x1)(r28:x_o x4 x5)(r29:xgy x5 x3 x6)(a9:x85 x25 x0)(r31:x9g x26 x27)(am:0<=(-2)*x10+x5+x24)(r33:0<=x5+(-1)*x13+x26+2*x1+(-2)*x11+x24)(al:0<= -1+(-1)*x15+x16+2*x8+(-1)*x21+x7+(-2)*x12+(-1)*x24)(r35:bZV x12)(ai:bZV x10)(ao:J9N x11 x12 x25)(aq:bZV x8)(aj:(0<= -1+x7+(-2)*x12+(-1)*x21\/0<=(-1)*x7+2*x12+x21))(r40:Jew x5 x13 x4 x21 x16 x8)(r41:JaZ x4 x10 x15 x1)(a8:J9N x10 x12 x1)
 : False:=by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
  (b 21 (b 10 (b 5 (efF yKk Jh3 (l yVN) (l yVU) (l yKl)) yW6) (b 15 (b 12 (b 11 yBQ yBR) (b 13 Jhc (b 14 yKn yKo))) (b 18 (b 16 Jhp (b 17 JjN yBS)) (b 19 yBT (b 20 Jng (l yKE)))))) (b 32 (b 26 (b 23 (b 22 yKq yBU) (b 24 yBV (b 25 yBW yC6))) (b 29 (b 27 yBX (b 28 yBY JYl)) (b 30 (l ywa) (b 31 JYO JYP)))) (b 37 (b 34 (b 33 yC7 yC8) (b 35 (l (q (a yW7 jVp))) (b 36 JiD JRj))) (b 40 (b 38 (l (o (q (a (a JkW jVN) jV9)) (q (a (a jVG jVI) jVv)))) (b 39 (l (o (q Jhr) (q (v 8)))) (l (o (q (a yKz jVx)) (q (a yKy jVW)))))) (b 41 (l yW8) (b 42 (l (o (q (a (a (a JPY jVD) jVo) (v 1))) (q (a (a (a jVY jVB) jVM) jVe)))) (l (o (q (a (a Jnu jVN) jVe)) (q (a (a jVB jVI) (v 1)))))))))))
  (d 35 (uD 0x169027) (d 2 (d 36 (d 28 (d 38 (jU 3150351 0x388850cc4842401223d28) (d 39 (s 4 6 8 0xc2291c590467) (d 41 JF (d 40 (s 4 6 8 0x9514d341f455) JG)))) (uD 0x11db25)) (d 37 (s 3 7 12 0x824d31740e09881261192) (d 40 (s 4 6 7 0x2541841f416) (d 41 JF (d 29 (s 3 8 18 0x1094100909504a487251484151402b10162a) (d 39 (s 3 5 15 0x42746298a421284b128) (d 4 (d 28 (uNl 0x22f1e21e632f3133214b15907cd213f16b0) (s 3 8 20 0x528130585a804050416b3a388240585d19394158)) (d 28 JG (d 3 (jU 4264339 0x7cfb1a799cbec080fb0f37c00cbc) (jU 4264341 0x1f3ec69e61197d0521f61a494d08cb4)))))))))) (d 42 (d 38 (jU 4264338 0x7d85ab54e526a84484109cae8c4) (s 3 8 16 0xc312140f32310b311808095962181830)) (uFI 0x8e850a42e8501042608a0))))
  (((((r0&r1)&r2&r3&r4)&(r5&r6)&r7&r8&r9)&((r10&r11)&r12&r13&r14)&(a7&r16&ab)&r18&ak&r20)&(((r21&ap)&r23&r24&r25)&(r26&r27&r28)&r29&a9&r31)&((am&r33)&al&r35&ai)&(ao&aq&aj)&r40&r41&a8) (by decide +kernel)
theorem qPK (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28:ℤ)
 (r0:x92 x17 x9)(r1:x_z x18 x17 x24)(r2:J5N x19 x17 x7 x14)(r3:J6d x19 x17 x7 x14)(r4:x9g x20 x7)(r5:J54 x20 x7 x19)(r6:J5d x13 x21)(r7:xb9 x4 x10)(r8:0<=1+(-1)*x5+x13+(-1)*x27+(-2)*x1+2*x11)(r9:xb9 x7 x12)(r10:0<=x14)(r11:J4n x7 x14 x22 x26)(r12:xAz x7 x14 x22 x26)(r13:xcJ x24 x22 x13)(r14:0<=x17)(a7:x_s x9 x15)(r16:x85 x16 x18)(ab:0<=x26)(r18:0<=x28)(ak:xvq x22 x8 x0)(r20:x85 x23 x20)(r21:0<=x13)(ap:x9g x26 x21)(r23:0<=x2+x15)(r24:0<=x23+4*x1)(r25:J9A x4 x15 x7 x1)(r26:Ja9 x4 x15 x7 x1)(r27:x_v x5 x22 x13 x16 x7 x1)(r28:x_u x5 x22 x13 x16 x7 x1)(r29:xKI x3 x22 x13 x2 x7 x1)(a9:xKF x6 x22 x13 x27 x7 x1)(r31:x_o x4 x5)(am:xgy x5 x3 x6)(r33:x85 x26 x0)(al:x9g x27 x28)(r35:0<=(-2)*x10+x5+x25)(ai:0<=x5+(-1)*x13+x27+2*x1+(-2)*x11+x25)(ao:0<= -1+(-1)*x15+x16+2*x8+(-1)*x22+x7+(-2)*x12+(-1)*x25)(aq:(0<=1+(-1)*x1+(-1)*x11+(-1)*x4+(-1)*x7\/0<= -2+x1+x11+x4+x7))(aj:xnU x12)(r40:bZV x4)(r41:Jau x7 x12 x22 x26)(a8:(0<= -1+(-1)*x20+x7+(-1)*x12+(-2)*x1\/0<=x20+(-1)*x7+x12+2*x1))(r43:(0<=1+x5+(-1)*x13+(-1)*x4+x15+(-1)*x8\/0<= -2+(-1)*x5+x13+x4+(-1)*x15+x8))(r44:(0<= -2+x4+(-1)*x10+(-1)*x15+(-1)*x22+x8+x7+(-1)*x12\/0<=1+(-1)*x4+x10+x15+x22+(-1)*x8+(-1)*x7+x12))
 : False:=by
 exact Gap74.uci (jYJ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28)
  (eft yKk Vwx (l Vwu) (l yVU) (l (q (a jVS jVF))) (l yKl) (l (o JYb yr0)) yC5 (l (q (a (a (a (a Jnb jVL) jVm) Jhl) xnV))) ywx Jl6 (l (q Vwy)) (l (q Vwz)) (l VwA) Jhc yKn yKo Jk3 JiS (l (q VwB)) yKt Jng (l (q (a jVV jVx))) (l yKE) (l VwD) (l (q (a VwE JhM))) (l (q (a VwF Jlp))) (l (q VwG)) (l (q (a (a (a (a (a JgC jVO) Jg6) jVr) Jgb) Jlp))) (l VwH) (l VwI) JYl (l ywa) yKu yJx (l (q (a (a Jar (v 5)) jVv))) (l (q (a (a (a (a (a (v 5) jVk) jVX) Jh5) xhL) jVv))) (l (q (a (a (a (a (a (a Jna jVc) xcf) jVb) (v 7)) JfX) jV9))) (l (o (q (a (a (a yKm jVJ) jVY) jVF)) (q (a (a (a (a JfZ (v 1)) jVG) (v 4)) (v 7))))) Jp5 yC4 (l (o (q (a (a yKB jVb) jVs)) (q (a (a yKC jVO) jVV)))) (l (o (q (a (a (a Jn5 (v 7)) jVN) Jhl)) (q (a (a (a jVS jVF) jVI) Jh5)))) (l (o (q (a (a (a (a (a (k 1) (v 5)) jVk) jVY) jVM) jVA)) (q (a (a (a (a (a JfZ jVE) jVL) (v 4)) jVo) (v 8))))) (l (o (q (a (a (a (a (a (a yCa jVD) jVo) jVb) (v 8)) (v 7)) jVN)) (q (a (a (a (a (a (a Jrh jVB) jVM) jVO) jVA) jVF) jVI)))))
  (d 32 (s 3 5 15 0x4630942499c628646c8) (d 6 (d 1 (d 38 (d 39 (jU 4196758 0x18ca6a528ccccd52d4a50a952e1296454) (d 3 (jU 4262294 0x63d10ee879bcd2eb8b98340e28366201a) (d 40 (d 41 (uP 0x574885029) (d 5 (d 42 (uP 0x5146a9224) (d 43 (s 4 6 7 0x2541749f418) (d 44 (s 3 6 11 0x2141758e4d8791518) (d 31 (jU 3181071 0x3a5c38e0e8e3221c0e83) (uO 0xa3f))))) (d 42 (uP 0x5146a9224) (d 44 (s 3 7 15 0x1048274c4458846d0c094264d30) (d 31 (uIA 0xa44883820a3410c0c30aa36248692c20f11) (uO 0xa3f)))))) (jU 4262293 0x924c0c12168e5824e331830690098c)))) (d 5 (s 3 6 22 0x8204104208618494d0810858721410518) (d 3 (s 3 6 21 0x2182082186240b220821c148608092b0) (s 2 6 24 0x82041181145924f3219086c422141034d218)))) (s 3 5 15 0x4634536304610b8d518)) (d 1 (d 43 (s 4 6 7 0x2541749f418) (s 4 6 12 0xa554134924105d4410)) (s 3 5 16 0x8c68a54a48c217185118))))
  (((((r0&r1)&r2&r3&r4)&(r5&r6&r7)&r8&r9&r10)&((r11&r12)&r13&r14&a7)&(r16&ab&r18)&ak&r20&r21)&(((ap&r23)&r24&r25&r26)&(r27&r28&r29)&a9&r31&am)&((r33&al&r35)&ai&ao&aq)&(aj&r40&r41)&a8&r43&r44) (by decide +kernel)
theorem qPL (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ℤ)
 (r0:x92 x17 x9)(r1:x_z x18 x17 x23)(r2:J6i x19 x17 x7 x14)(r3:J5H x19 x17 x7 x14)(r4:J5I x20 x7 x19)(r5:xb9 x4 x10)(r6:0<=1+(-1)*x5+x13+(-1)*x26+(-2)*x1+2*x11)(r7:xb9 x7 x12)(r8:0<=x7)(r9:0<=1+x14)(r10:xAz x7 x14 x21 x25)(r11:xcJ x23 x21 x13)(r12:0<=x17)(r13:J5F x9 x15)(r14:J6c x16 x18)(a7:0<=x25)(r16:0<=x27)(a9:xvq x21 x8 x0)(r18:x85 x22 x20)(ai:0<=x13)(r20:0<=3+x2+x15)(r21:0<=x22+4*x1)(am:J4q x4 x15 x7 x1)(r23:J4K x4 x15 x7 x1)(r24:x_v x5 x21 x13 x16 x7 x1)(r25:x_u x5 x21 x13 x16 x7 x1)(r26:xKI x3 x21 x13 x2 x7 x1)(r27:xKF x6 x21 x13 x26 x7 x1)(r28:x_o x4 x5)(r29:xgy x5 x3 x6)(a8:x85 x25 x0)(r31:x9g x26 x27)(ak:0<=(-2)*x10+x5+x24)(r33:0<=x5+(-1)*x13+x26+2*x1+(-2)*x11+x24)(aj:0<= -6+(-1)*x15+x16+2*x8+(-1)*x21+x7+(-2)*x12+(-1)*x24)(r35:bZV x12)(ab:(0<=1+x1+x10+x12\/0<= -2+(-1)*x1+(-1)*x10+(-1)*x12))(al:J5K x11)
 : False:=by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
  (b 19 (b 9 (b 4 (b 2 yKp (b 3 (l (q VwU)) yW0)) (b 6 (b 5 yW1 yC5) (b 7 yKD (b 8 ywx JYj)))) (b 14 (b 11 (b 10 (l (q ywC)) yBQ) (b 12 yBR (b 13 Jhc (l yW2)))) (b 16 (b 15 (l yW3) Jhp) (b 17 JjN (b 18 yBS yBT))))) (b 28 (b 23 (b 21 (b 20 Jng (l (q (a yJK jVM)))) (b 22 yKq yBU)) (b 25 (b 24 yBV yBW) (b 26 yC6 (b 27 yBX yBY)))) (b 33 (b 30 (b 29 JYl (l ywa)) (b 31 JYO (b 32 JYP yC7))) (b 35 (b 34 yC8 (l (q (a yW9 jVp)))) (b 36 JiD (b 37 (l (o yWa yWb)) (l yKI)))))))
  (d 29 (d 36 (s 4 6 10 0x85145049051245f) JH) (d 35 (uD 0x169027) (d 4 (d 36 (d 37 (d 28 (jU 3182997 0x7661c8721d9120870404098f0) (s 2 7 22 0x1110230083030c488d346084208148112084d84)) (jU 4264337 0x1eacc6b19ce78819ce34c41f8)) JH) (d 36 (d 37 (d 28 (d 1 (s 3 6 18 0x431658219cd06d960842b20a329) JI) (d 1 (d 3 (s 2 6 23 0x2271d41d2c814611c41891a19cb44204918) (s 2 6 23 0x229254256c834e324420b1a11193530db18)) JI)) (d 3 (jU 4264464 0x7af31ac6738f10339d18058) (s 2 6 19 0x216104904514c6111450285184190))) JH))))
  (((((r0&r1)&r2&r3)&(r4&r5)&r6&r7&r8)&((r9&r10)&r11&r12&r13)&(r14&a7)&r16&a9&r18)&(((ai&r20)&r21&am)&(r23&r24)&r25&r26&r27)&((r28&r29)&a8&r31&ak)&(r33&aj)&r35&ab&al) (by decide +kernel)
theorem qPM (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ℤ)
 (r0:x92 x17 x9)(r1:x_z x18 x17 x23)(r2:J5H x19 x17 x7 x14)(r3:J5I x20 x7 x19)(r4:xb9 x4 x10)(r5:0<=1+(-1)*x5+x13+(-1)*x26+(-2)*x1+2*x11)(r6:xb9 x7 x12)(r7:0<=x7)(r8:0<=1+x14)(r9:xAz x7 x14 x21 x25)(r10:xcJ x23 x21 x13)(r11:0<=x17)(r12:J5F x9 x15)(r13:J6c x16 x18)(r14:0<=x25)(a7:0<=x27)(r16:xvq x21 x8 x0)(a9:x85 x22 x20)(r18:0<=3+x2+x15)(ab:0<=x22+4*x1)(r20:J4q x4 x15 x7 x1)(r21:J4K x4 x15 x7 x1)(ak:x_v x5 x21 x13 x16 x7 x1)(r23:x_u x5 x21 x13 x16 x7 x1)(r24:xKI x3 x21 x13 x2 x7 x1)(r25:xKF x6 x21 x13 x26 x7 x1)(r26:x_o x4 x5)(r27:xgy x5 x3 x6)(r28:x85 x25 x0)(r29:x9g x26 x27)(a8:0<=(-2)*x10+x5+x24)(r31:0<=x5+(-1)*x13+x26+2*x1+(-2)*x11+x24)(aj:0<= -6+(-1)*x15+x16+2*x8+(-1)*x21+x7+(-2)*x12+(-1)*x24)(r33:bZV x12)(ai:(0<=1+x1+x10+x12\/0<= -2+(-1)*x1+(-1)*x10+(-1)*x12))(r35:J5K x11)
 : False:=by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
  (b 18 (b 9 (b 4 (b 2 yKp (b 3 yW0 yW1)) (b 6 (b 5 yC5 yKD) (b 7 ywx (b 8 JYj (l (q ywC)))))) (b 13 (b 11 (b 10 yBQ yBR) (b 12 Jhc (l yW2))) (b 15 (b 14 (l yW3) Jhp) (b 16 JjN (b 17 yBS yBT))))) (b 27 (b 22 (b 20 (b 19 (l (q (a yJK jVM))) yKq) (b 21 yBU yBV)) (b 24 (b 23 yBW yC6) (b 25 yBX (b 26 yBY JYl)))) (b 31 (b 29 (b 28 (l ywa) JYO) (b 30 JYP yC7)) (b 33 (b 32 yC8 (l (q (a yW9 jVp)))) (b 34 JiD (b 35 (l (o yWa yWb)) (l yKI)))))))
  (d 27 (d 34 (s 4 6 10 0x85145049051145e) JJ) (d 33 (uD 0x165026) (d 34 (d 26 (d 1 (jU 3183117 0x1d999931398802780) JK) (d 1 (d 35 (d 3 (s 2 6 20 0x88c35035b20d34c31021710531d355) (d 2 (s 2 7 23 0x109e3d40f4d901a3463c40d26321025e5d1832630) (s 2 6 23 0x229254256c834d324420b1a11193530cb18))) (d 3 (jU 4264337 0x3d598d6339cf08339c698858) (d 2 (jU 4264464 0x7af31ac6738f08339d18038) (s 2 6 19 0x216104904514c5111450285184150)))) JK)) JJ)))
  (((((r0&r1)&r2&r3)&(r4&r5)&r6&r7&r8)&((r9&r10)&r11&r12)&(r13&r14)&a7&r16&a9)&(((r18&ab)&r20&r21)&(ak&r23)&r24&r25&r26)&((r27&r28)&r29&a8)&(r31&aj)&r33&ai&r35) (by decide +kernel)
theorem Kei {zF zH zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zl zm zo zpi zth zv zy zyy zzd:ℤ} (st:uev ze zi zb zH)(r5:(za>=0))(r6:(zh>=(-zi)))(r7:J77 za zh zo zy)(r8:J5k zth zo zg)(r9:(zm>=0))(r11:J7l zm zi zk)(r12:J84 zl zm zth zi)(r13:(zy>=0))(aq:(zzd>=0))(r18:J79 zo zd zF)(r23:J7s zpi za zi zm ze zh)(r28:(zg>=0))(aC:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))(aw:J93 zT zk zi)(aA:Jag zpi ze zR)(r44:J8e zX zk zH za zR)(al:J8d zY zo zg zl za zR)(am:J7q zU zo zg zT za zR)(r47:J7K zZz zo zg zyy za zR)(r48:J7Y zX zY)(ao:J7h zU zZz zY)(ap:(zy=zF))(av:(zyy=zzd))(r68:(((((zX+(2*zR))-(zX%2))-zY)-(2*zR))<=zv))(r69:((-(((zY-(zg-zyy))+(2*zR))%2))<=zv))
 :0<=(((((((0+(1*zk))+((-1)*zl))+((-2)*zd))+(1*zo))+((-1)*(za%2)))+(5*zi))+(1*zv)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let a8:ℤ:=((1+zm)/2)
  let ak:ℤ:=(max (0) (2*zm-zth))
  let a7:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let a9:ℤ:=(max (za+3*0) (a7))
  let ab:ℤ:=((zX)/2)
  let ai:ℤ:=((zY-zg+zyy+2*zR)/2)
  let aj:ℤ:=((za)/2)
  refine qPI zF zR zT zU zX zY zZz za zd a8 ab ai aj zg zh zk zl zm ak a7 a9 zo zpi zth zv zy zyy zzd ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r11;omega) (by clear*-r12;omega) (by clear*-r13;omega) (by clear*-aq;omega) (by clear*-r18;omega) (by clear*-r23;omega) (by clear*-r28;omega) (by clear*-aw;omega) (by clear*-aA;omega) (by clear*-r44;omega) (by clear*-r44;omega) (by clear*-al;omega) (by clear*-al;omega) (by clear*-am;omega) (by clear*-r47;omega) (by clear*-r48;omega) (by clear*-ao;omega) (by clear*-ap;omega) (by clear*-av;omega) (by clear*-r68;omega) (by clear*-r69;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear*-;first|omega|dsimp +zetaDelta only;omega)
 ·let a8:ℤ:=((1+zm)/2)
  let ak:ℤ:=(max (0) (2*zm-zth))
  let a7:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let a9:ℤ:=(max (za+3*0) (a7))
  let ab:ℤ:=((zX)/2)
  let ai:ℤ:=((zY-zg+zyy+2*zR)/2)
  let aj:ℤ:=((za)/2)
  refine qPJ zF zR zT zU zX zY zZz za zd a8 ab ai aj zg zh zk zl zm ak a7 a9 zo zpi zth zv zy zyy zzd ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r11;omega) (by clear*-r12;omega) (by clear*-r13;omega) (by clear*-aq;omega) (by clear*-r18;omega) (by clear*-r23;omega) (by clear*-r28;omega) (by clear*-aw;omega) (by clear*-aA;omega) (by clear*-r44;omega) (by clear*-r44;omega) (by clear*-al;omega) (by clear*-al;omega) (by clear*-am;omega) (by clear*-r47;omega) (by clear*-r48;omega) (by clear*-ao;omega) (by clear*-ap;omega) (by clear*-av;omega) (by clear*-r68;omega) (by clear*-r69;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear*-;first|omega|dsimp +zetaDelta only;omega)
 ·let a8:ℤ:=((1+zm)/2)
  let ak:ℤ:=(max (0) (2*zm-zth))
  let a7:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let a9:ℤ:=(max (za+3*0) (a7))
  let aB:ℤ:=(if 0<zg then 1 else 0)
  let ab:ℤ:=((zX)/2)
  let ai:ℤ:=((zY-zg+zyy+2*zR)/2)
  let aj:ℤ:=((za)/2)
  refine qPK zF zR zT zU zX zY zZz za zd a8 ab ai aj zg zh zk zl zm ak a7 a9 aB zo zpi zth zv zy zyy zzd ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r11;omega) (by clear*-r12;omega) (by clear*-r13;omega) (by clear*-aq;omega) (by clear*-r18;omega) (by clear*-r23;omega) (by clear*-r28;omega) (by clear*-aC;omega) (by clear*-aw;omega) (by clear*-aA;omega) (by clear*-r44;omega) (by clear*-r44;omega) (by clear*-al;omega) (by clear*-al;omega) (by clear*-am;omega) (by clear*-r47;omega) (by clear*-r48;omega) (by clear*-ao;omega) (by clear*-ap;omega) (by clear*-av;omega) (by clear*-r68;omega) (by clear*-r69;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear*-;first|omega|dsimp +zetaDelta only;omega)
 ·let a8:ℤ:=((1+zm)/2)
  let ak:ℤ:=(max (0) (2*zm-zth))
  let a7:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let a9:ℤ:=(max (za+3*1) (a7))
  let ab:ℤ:=((zX)/2)
  let ai:ℤ:=((zY-zg+zyy+2*zR)/2)
  let aj:ℤ:=((za)/2)
  refine qPL zF zR zT zU zX zY zZz za zd a8 ab ai aj zg zh zk zl zm ak a7 a9 zo zpi zth zv zy zyy zzd ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r11;omega) (by clear*-r12;omega) (by clear*-r13;omega) (by clear*-aq;omega) (by clear*-r18;omega) (by clear*-r23;omega) (by clear*-r28;omega) (by clear*-aw;omega) (by clear*-aA;omega) (by clear*-r44;omega) (by clear*-r44;omega) (by clear*-al;omega) (by clear*-al;omega) (by clear*-am;omega) (by clear*-r47;omega) (by clear*-r48;omega) (by clear*-ao;omega) (by clear*-ap;omega) (by clear*-av;omega) (by clear*-r68;omega) (by clear*-r69;omega) (by clear*-no;omega) ?_ ?_ ?_ <;> (clear*-;first|omega|dsimp +zetaDelta only;omega)
 ·let a8:ℤ:=((1+zm)/2)
  let ak:ℤ:=(max (0) (2*zm-zth))
  let a7:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let a9:ℤ:=(max (za+3*1) (a7))
  let ab:ℤ:=((zX)/2)
  let ai:ℤ:=((zY-zg+zyy+2*zR)/2)
  let aj:ℤ:=((za)/2)
  refine qPM zF zR zT zU zX zY zZz za zd a8 ab ai aj zg zh zk zl zm ak a7 a9 zo zpi zth zv zy zyy zzd ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r11;omega) (by clear*-r12;omega) (by clear*-r13;omega) (by clear*-aq;omega) (by clear*-r18;omega) (by clear*-r23;omega) (by clear*-aw;omega) (by clear*-aA;omega) (by clear*-r44;omega) (by clear*-r44;omega) (by clear*-al;omega) (by clear*-al;omega) (by clear*-am;omega) (by clear*-r47;omega) (by clear*-r48;omega) (by clear*-ao;omega) (by clear*-ap;omega) (by clear*-av;omega) (by clear*-r68;omega) (by clear*-r69;omega) (by clear*-no;omega) ?_ ?_ ?_ <;> (clear*-;first|omega|dsimp +zetaDelta only;omega)
end ProximityPrize.SubmissionBinaryLower.uhf

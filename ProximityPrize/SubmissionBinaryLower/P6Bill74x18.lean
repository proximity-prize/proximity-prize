import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.P6Local74
import ProximityPrize.SubmissionBinaryLower.TreePack85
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
 (r0:wdV x17 x9)
 (r1:wk6 x18 x17 x23)
 (r2:wjT x19 x17)
 (r3:zFz x19 x17 x7 x14)
 (r4:wqK x20 x7 x19)
 (r5:web x4 x10)
 (r6:0<=1+(-1)*x5+x13+(-1)*x26+(-2)*x1+2*x11)
 (r7:web x7 x12)
 (r8:0<=x7)
 (r9:0<=x14)
 (r10:wnY x7 x14 x21 x25)
 (r11:wik x7 x14 x21 x25)
 (r12:weQ x23 x21 x13)
 (r13:0<=x17)
 (r14:wgw x9 x15)
 (r15:wdf x16 x18)
 (r16:0<=x25)
 (r17:0<=x27)
 (r18:who x21 x8 x0)
 (r19:wdf x22 x20)
 (r20:0<=x13)
 (r21:0<=x2+x15)
 (r22:wiF x22 x1)
 (r23:wnn x4 x15 x7 x1)
 (r24:wqo x4 x15 x7 x1)
 (r25:wlJ x5 x21 x13 x16 x7 x1)
 (r26:wmP x5 x21 x13 x16 x7 x1)
 (r27:wki x3 x21 x13 x2 x7 x1)
 (r28:wj1 x6 x21 x13 x26 x7 x1)
 (r29:wjW x4 x5)
 (r30:wfS x5 x3 x6)
 (r31:wdf x25 x0)
 (r32:wdH x26 x27)
 (r33:0<=(-2)*x10+x5+x24)
 (r34:0<=x5+(-1)*x13+x26+2*x1+(-2)*x11+x24)
 (r35:0<=-1+(-1)*x15+x16+2*x8+(-1)*x21+x7+(-2)*x12+(-1)*x24)
 (r36:zhZ x7 x12)
 (r37:bZV x1)
 (r38:qCK x7 x12 x21 x25)
 (r39:VSl x5 x13 x4 x21 x16 x8)
 (r40:zeo x21 x8)
 (r41:(0<=-1+(-1)*x9+x4+(-1)*x10+x7+(-1)*x12+x1\/0<=x9+(-1)*x4+x10+(-1)*x7+x12+(-1)*x1))
 (r42:bZV x11)
 : False := by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
  (b 21 (b 10 (b 5 (b 2 XdX (b 3 (l jVhy) (b 4 (l (o jVh0 (q jVh1))) (l jZc)))) jVrZ) (b 15 (b 12 (b 11 (l (q jVh2)) jO7) (b 13 jUF (b 14 wwZ jPE))) (b 18 (b 16 FeN (b 17 wvA zfE)) (b 19 Fdy (b 20 jMc wzS))))) (b 32 (b 26 (b 23 (b 22 (l jViM) (l (q (zRy~wrt)))) (b 24 jl0 (b 25 jsM jMD))) (b 29 (b 27 XhM (b 28 jRn Fbz)) (b 30 qSV (b 31 (l jMb) xuE)))) (b 37 (b 34 (b 33 xvx XfX) (b 35 Xbx (b 36 (l (q (jVra~jVp))) (l (o (q VPA) (q Xn8)))))) (b 40 (b 38 xEO (b 39 (l (o (q (VPA~jVx~jV9)) (q (Xn8~jVW~jVv)))) (l jVrb))) (b 41 (l (o (q VCZ) (q (qfI~jVA)))) (b 42 (l (o (q (a (a (a (a (a zwj (v 4)) jVD) (v 7)) jVN) (v 1))) (q (a (a (a (a (a (v 9) jVY) jVB) jVF) jVI) jVe)))) zh3))))))
  (d 36 (d 29 (d 1 (d 38 JA (d 39 JB (s 4 6 9 0x20454468852b61))) (d 39 JB (d 38 JA (d 40 (uP 0x414291632) JD)))) (d 38 JA (d 40 (uP 0x414291632) (d 39 JB (d 1 (d 30 (jU 3183117 0x877c2a1698910371) (d 4 (uDa 0x40848e0c081061b26324934) (d 3 (uEs 0x61ede119caec0808c211a700518) (s 3 6 17 0x20dc949a40a2094184cd209610)))) JD))))) (d 41 (d 1 (s 3 6 15 0x24c0828e349209519213210) (jU 5280144 0x2f37c99a635e6047079f1ef02c)) (d 1 (d 37 (d 3 (d 4 JE (uIW 0x61e635a310338c65f3900718)) (d 4 JE (uDl 0x2e3cc6b47286718c9eb30c0318))) (d 42 (jU 4262290 0x1f6b443c96b631128860c2b6528) (d 30 (s 4 6 12 0x95145049049149145e) (s 3 5 15 0x5110429094bd29432e8)))) JC)))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,⟨r16,r17⟩⟩,⟨r18,⟨r19,r20⟩⟩⟩⟩⟩,⟨⟨⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩,⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨r30,r31⟩⟩⟩⟩,⟨⟨⟨r32,r33⟩,⟨r34,⟨r35,r36⟩⟩⟩,⟨⟨r37,⟨r38,r39⟩⟩,⟨r40,⟨r41,r42⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCki {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ℤ}
 (r0:wdV x17 x9)
 (r1:0<=x18)
 (r2:wk6 x18 x17 x23)
 (r3:zbD x19 x17 x7 x14)
 (r4:wqK x20 x7 x19)
 (r5:web x4 x10)
 (r6:0<=1+(-1)*x5+x13+(-1)*x26+(-2)*x1+2*x11)
 (r7:web x7 x12)
 (r8:0<=x7)
 (r9:0<=x14)
 (r10:wik x7 x14 x21 x25)
 (r11:weQ x23 x21 x13)
 (r12:0<=x17)
 (r13:wgw x9 x15)
 (r14:wdf x16 x18)
 (r15:0<=x25)
 (r16:0<=x27)
 (r17:who x21 x8 x0)
 (r18:wdf x22 x20)
 (r19:0<=x13)
 (r20:0<=x2+x15)
 (r21:0<=x22+4*x1)
 (r22:wnn x4 x15 x7 x1)
 (r23:wqo x4 x15 x7 x1)
 (r24:wlJ x5 x21 x13 x16 x7 x1)
 (r25:wmP x5 x21 x13 x16 x7 x1)
 (r26:wki x3 x21 x13 x2 x7 x1)
 (r27:wj1 x6 x21 x13 x26 x7 x1)
 (r28:wjW x4 x5)
 (r29:wfS x5 x3 x6)
 (r30:wdf x25 x0)
 (r31:wdH x26 x27)
 (r32:0<=(-2)*x10+x5+x24)
 (r33:0<=x5+(-1)*x13+x26+2*x1+(-2)*x11+x24)
 (r34:0<=-1+(-1)*x15+x16+2*x8+(-1)*x21+x7+(-2)*x12+(-1)*x24)
 (r35:bZV x12)
 (r36:bZV x10)
 (r37:xiN x11 x12 x25)
 (r38:bZV x8)
 (r39:(0<=-1+x7+(-2)*x12+(-1)*x21\/0<=(-1)*x7+2*x12+x21))
 (r40:VSl x5 x13 x4 x21 x16 x8)
 (r41:xQB x4 x10 x15 x1)
 (r42:xiN x10 x12 x1)
 : False := by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
  (b 21 (b 10 (b 5 (efF jOQ wtP (l jVhx) (l VIV) (l jZc)) jVrZ) (b 15 (b 12 (b 11 jO7 jUF) (b 13 wwZ (b 14 jPE FeN))) (b 18 (b 16 wvA (b 17 zfE Fdy)) (b 19 jMc (b 20 wzS (l jViM)))))) (b 32 (b 26 (b 23 (b 22 Vc7 jl0) (b 24 jsM (b 25 jMD XhM))) (b 29 (b 27 jRn (b 28 Fbz qSV)) (b 30 (l jMb) (b 31 xuE xvx)))) (b 37 (b 34 (b 33 XfX Xbx) (b 35 (l (q (jVra~jVp))) (b 36 zre zSG))) (b 40 (b 38 (l (o (q (zwu~jVN~jV9)) (q (jVG~jVI~jVv)))) (b 39 (l (o (q zj1) (q (v 8)))) (l (o (q (Xmk~jVx)) (q (VK1~jVW)))))) (b 41 (l jVrb) (b 42 (l (o (q (a (qLQ~jVD~jVo) (v 1))) (q (jVY~jVB~jVM~jVe)))) (l (o (q (zHs~jVN~jVe)) (q (a (jVB~jVI) (v 1)))))))))))
  (d 35 (uD 0x169027) (d 2 (d 36 (d 28 (d 38 (jU 3150351 0x388850cc4842401223d28) (d 39 (s 4 6 8 0xc2291c590467) (d 41 JF (d 40 (s 4 6 8 0x9514d341f455) JG)))) (uD 0x11db25)) (d 37 (s 3 7 12 0x824d31740e09881261192) (d 40 (s 4 6 7 0x2541841f416) (d 41 JF (d 29 (s 3 8 18 0x1094100909504a487251484151402b10162a) (d 39 (s 3 5 15 0x42746298a421284b128) (d 4 (d 28 (uNl 0x22f1e21e632f3133214b15907cd213f16b0) (s 3 8 20 0x528130585a804050416b3a388240585d19394158)) (d 28 JG (d 3 (jU 4264339 0x7cfb1a799cbec080fb0f37c00cbc) (jU 4264341 0x1f3ec69e61197d0521f61a494d08cb4)))))))))) (d 42 (d 38 (jU 4264338 0x7d85ab54e526a84484109cae8c4) (s 3 8 16 0xc312140f32310b311808095962181830)) (uFI 0x8e850a42e8501042608a0))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,⟨r16,r17⟩⟩,⟨r18,⟨r19,r20⟩⟩⟩⟩⟩,⟨⟨⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩,⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨r30,r31⟩⟩⟩⟩,⟨⟨⟨r32,r33⟩,⟨r34,⟨r35,r36⟩⟩⟩,⟨⟨r37,⟨r38,r39⟩⟩,⟨r40,⟨r41,r42⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCkj {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28:ℤ}
 (r0:wdV x17 x9)
 (r1:wk6 x18 x17 x24)
 (r2:wvy x19 x17 x7 x14)
 (r3:zbD x19 x17 x7 x14)
 (r4:wdH x20 x7)
 (r5:wqK x20 x7 x19)
 (r6:wpJ x13 x21)
 (r7:web x4 x10)
 (r8:0<=1+(-1)*x5+x13+(-1)*x27+(-2)*x1+2*x11)
 (r9:web x7 x12)
 (r10:0<=x14)
 (r11:wnY x7 x14 x22 x26)
 (r12:wik x7 x14 x22 x26)
 (r13:weQ x24 x22 x13)
 (r14:0<=x17)
 (r15:wgw x9 x15)
 (r16:wdf x16 x18)
 (r17:0<=x26)
 (r18:0<=x28)
 (r19:who x22 x8 x0)
 (r20:wdf x23 x20)
 (r21:0<=x13)
 (r22:wdH x26 x21)
 (r23:0<=x2+x15)
 (r24:0<=x23+4*x1)
 (r25:qbX x4 x15 x7 x1)
 (r26:qvm x4 x15 x7 x1)
 (r27:wlJ x5 x22 x13 x16 x7 x1)
 (r28:wmP x5 x22 x13 x16 x7 x1)
 (r29:wki x3 x22 x13 x2 x7 x1)
 (r30:wj1 x6 x22 x13 x27 x7 x1)
 (r31:wjW x4 x5)
 (r32:wfS x5 x3 x6)
 (r33:wdf x26 x0)
 (r34:wdH x27 x28)
 (r35:0<=(-2)*x10+x5+x25)
 (r36:0<=x5+(-1)*x13+x27+2*x1+(-2)*x11+x25)
 (r37:0<=-1+(-1)*x15+x16+2*x8+(-1)*x22+x7+(-2)*x12+(-1)*x25)
 (r38:(0<=1+(-1)*x1+(-1)*x11+(-1)*x4+(-1)*x7\/0<=-2+x1+x11+x4+x7))
 (r39:wgM x12)
 (r40:bZV x4)
 (r41:qCK x7 x12 x22 x26)
 (r42:(0<=-1+(-1)*x20+x7+(-1)*x12+(-2)*x1\/0<=x20+(-1)*x7+x12+2*x1))
 (r43:(0<=1+x5+(-1)*x13+(-1)*x4+x15+(-1)*x8\/0<=-2+(-1)*x5+x13+x4+(-1)*x15+x8))
 (r44:(0<=-2+x4+(-1)*x10+(-1)*x15+(-1)*x22+x8+x7+(-1)*x12\/0<=1+(-1)*x4+x10+x15+x22+(-1)*x8+(-1)*x7+x12))
 : False := by
 exact Gap74.uci (jYJ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28)
  (eft jOQ jVh4 (l jVhz) (l VIV) (l (q (jVS~jVF))) (l jZc) (l (o xd7 xw7)) Vwx (l (q (qpE~jVL~jVm~wuD~wgh))) jq7 zdm (l (q jVh5)) (l (q jVh6)) (l jVh7) wwZ jPE FeN zfM zoO (l (q jVh8)) jjU wzS (l (q (jVV~jVx))) (l jViM) (l jViA) (l (q (jVrM~wrt))) (l (q (jVrN~zef))) (l (q jViB)) (l (q (wkw~jVO~whA~jVr~wiD~zef))) (l jViC) (l jVrP) qSV (l jMb) Vkc jTp (l (q (a (a wfP (v 5)) jVv))) (l (q (a (a (a (a (a (v 5) jVk) jVX) wph) wf1) jVv))) (l (q (a (a (a (qdh~jVc~wf8~jVb) (v 7)) wgT) jV9))) (l (o (q (VFB~jVJ~jVY~jVF)) (q (a (a (a (a wh9 (v 1)) jVG) (v 4)) (v 7))))) qMF xLO (l (o (q (VPA~jVb~jVs)) (q (Xn8~jVO~jVV)))) (l (o (q (a (a (a qhO (v 7)) jVN) wuD)) (q (jVS~jVF~jVI~wph)))) (l (o (q (a (a (a (a (a (k 1) (v 5)) jVk) jVY) jVM) jVA)) (q (a (a (a (wh9~jVE~jVL) (v 4)) jVo) (v 8))))) (l (o (q (a (a (a (VWK~jVD~jVo~jVb) (v 8)) (v 7)) jVN)) (q (qUL~jVB~jVM~jVO~jVA~jVF~jVI)))))
  (d 32 (s 3 5 15 0x4630942499c628646c8) (d 6 (d 1 (d 38 (d 39 (jU 4196758 0x18ca6a528ccccd52d4a50a952e1296454) (d 3 (jU 4262294 0x63d10ee879bcd2eb8b98340e28366201a) (d 40 (d 41 (uP 0x574885029) (d 5 (d 42 (uP 0x5146a9224) (d 43 (s 4 6 7 0x2541749f418) (d 44 (s 3 6 11 0x2141758e4d8791518) (d 31 (jU 3181071 0x3a5c38e0e8e3221c0e83) (uO 0xa3f))))) (d 42 (uP 0x5146a9224) (d 44 (s 3 7 15 0x1048274c4458846d0c094264d30) (d 31 (uIA 0xa44883820a3410c0c30aa36248692c20f11) (uO 0xa3f)))))) (jU 4262293 0x924c0c12168e5824e331830690098c)))) (d 5 (s 3 6 22 0x8204104208618494d0810858721410518) (d 3 (s 3 6 21 0x2182082186240b220821c148608092b0) (s 2 6 24 0x82041181145924f3219086c422141034d218)))) (s 3 5 15 0x4634536304610b8d518)) (d 1 (d 43 (s 4 6 7 0x2541749f418) (s 4 6 12 0xa554134924105d4410)) (s 3 5 16 0x8c68a54a48c217185118))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,⟨r6,r7⟩⟩,⟨r8,⟨r9,r10⟩⟩⟩⟩,⟨⟨⟨r11,r12⟩,⟨r13,⟨r14,r15⟩⟩⟩,⟨⟨r16,⟨r17,r18⟩⟩,⟨r19,⟨r20,r21⟩⟩⟩⟩⟩,⟨⟨⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩,⟨⟨r27,⟨r28,r29⟩⟩,⟨r30,⟨r31,r32⟩⟩⟩⟩,⟨⟨⟨r33,⟨r34,r35⟩⟩,⟨r36,⟨r37,r38⟩⟩⟩,⟨⟨r39,⟨r40,r41⟩⟩,⟨r42,⟨r43,r44⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCkk {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ℤ}
 (r0:wdV x17 x9)
 (r1:wk6 x18 x17 x23)
 (r2:ze5 x19 x17 x7 x14)
 (r3:wyq x19 x17 x7 x14)
 (r4:wye x20 x7 x19)
 (r5:web x4 x10)
 (r6:0<=1+(-1)*x5+x13+(-1)*x26+(-2)*x1+2*x11)
 (r7:web x7 x12)
 (r8:0<=x7)
 (r9:0<=1+x14)
 (r10:wik x7 x14 x21 x25)
 (r11:weQ x23 x21 x13)
 (r12:0<=x17)
 (r13:wwq x9 x15)
 (r14:wyB x16 x18)
 (r15:0<=x25)
 (r16:0<=x27)
 (r17:who x21 x8 x0)
 (r18:wdf x22 x20)
 (r19:0<=x13)
 (r20:0<=3+x2+x15)
 (r21:0<=x22+4*x1)
 (r22:wnn x4 x15 x7 x1)
 (r23:wqo x4 x15 x7 x1)
 (r24:wlJ x5 x21 x13 x16 x7 x1)
 (r25:wmP x5 x21 x13 x16 x7 x1)
 (r26:wki x3 x21 x13 x2 x7 x1)
 (r27:wj1 x6 x21 x13 x26 x7 x1)
 (r28:wjW x4 x5)
 (r29:wfS x5 x3 x6)
 (r30:wdf x25 x0)
 (r31:wdH x26 x27)
 (r32:0<=(-2)*x10+x5+x24)
 (r33:0<=x5+(-1)*x13+x26+2*x1+(-2)*x11+x24)
 (r34:0<=-6+(-1)*x15+x16+2*x8+(-1)*x21+x7+(-2)*x12+(-1)*x24)
 (r35:bZV x12)
 (r36:(0<=1+x1+x10+x12\/0<=-2+(-1)*x1+(-1)*x10+(-1)*x12))
 (r37:wwj x11)
 : False := by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
  (b 19 (b 9 (b 4 (b 2 XdX (b 3 (l (q jVrY)) jViG)) (b 6 (b 5 jViH Vwx) (b 7 jViL (b 8 jq7 xuK)))) (b 14 (b 11 (b 10 (l (q xvR)) jO7) (b 12 jUF (b 13 wwZ (l jViI)))) (b 16 (b 15 (l jViJ) wvA) (b 17 zfE (b 18 Fdy jMc))))) (b 28 (b 23 (b 21 (b 20 wzS (l (q (Xm0~jVM)))) (b 22 Vc7 jl0)) (b 25 (b 24 jsM jMD) (b 26 XhM (b 27 jRn Fbz)))) (b 33 (b 30 (b 29 qSV (l jMb)) (b 31 xuE (b 32 xvx XfX))) (b 35 (b 34 Xbx (l (q (jVrc~jVp)))) (b 36 zre (b 37 (l (o jVrd jVre)) (l jViN)))))))
  (d 29 (d 36 (s 4 6 10 0x85145049051245f) JH) (d 35 (uD 0x169027) (d 4 (d 36 (d 37 (d 28 (jU 3182997 0x7661c8721d9120870404098f0) (s 2 7 22 0x1110230083030c488d346084208148112084d84)) (jU 4264337 0x1eacc6b19ce78819ce34c41f8)) JH) (d 36 (d 37 (d 28 (d 1 (s 3 6 18 0x431658219cd06d960842b20a329) JI) (d 1 (d 3 (s 2 6 23 0x2271d41d2c814611c41891a19cb44204918) (s 2 6 23 0x229254256c834e324420b1a11193530db18)) JI)) (d 3 (jU 4264464 0x7af31ac6738f10339d18058) (s 2 6 19 0x216104904514c6111450285184190))) JH))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,⟨r12,r13⟩⟩⟩,⟨⟨r14,r15⟩,⟨r16,⟨r17,r18⟩⟩⟩⟩⟩,⟨⟨⟨⟨r19,r20⟩,⟨r21,r22⟩⟩,⟨⟨r23,r24⟩,⟨r25,⟨r26,r27⟩⟩⟩⟩,⟨⟨⟨r28,r29⟩,⟨r30,⟨r31,r32⟩⟩⟩,⟨⟨r33,r34⟩,⟨r35,⟨r36,r37⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCkl {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ℤ}
 (r0:wdV x17 x9)
 (r1:wk6 x18 x17 x23)
 (r2:wyq x19 x17 x7 x14)
 (r3:wye x20 x7 x19)
 (r4:web x4 x10)
 (r5:0<=1+(-1)*x5+x13+(-1)*x26+(-2)*x1+2*x11)
 (r6:web x7 x12)
 (r7:0<=x7)
 (r8:0<=1+x14)
 (r9:wik x7 x14 x21 x25)
 (r10:weQ x23 x21 x13)
 (r11:0<=x17)
 (r12:wwq x9 x15)
 (r13:wyB x16 x18)
 (r14:0<=x25)
 (r15:0<=x27)
 (r16:who x21 x8 x0)
 (r17:wdf x22 x20)
 (r18:0<=3+x2+x15)
 (r19:0<=x22+4*x1)
 (r20:wnn x4 x15 x7 x1)
 (r21:wqo x4 x15 x7 x1)
 (r22:wlJ x5 x21 x13 x16 x7 x1)
 (r23:wmP x5 x21 x13 x16 x7 x1)
 (r24:wki x3 x21 x13 x2 x7 x1)
 (r25:wj1 x6 x21 x13 x26 x7 x1)
 (r26:wjW x4 x5)
 (r27:wfS x5 x3 x6)
 (r28:wdf x25 x0)
 (r29:wdH x26 x27)
 (r30:0<=(-2)*x10+x5+x24)
 (r31:0<=x5+(-1)*x13+x26+2*x1+(-2)*x11+x24)
 (r32:0<=-6+(-1)*x15+x16+2*x8+(-1)*x21+x7+(-2)*x12+(-1)*x24)
 (r33:bZV x12)
 (r34:(0<=1+x1+x10+x12\/0<=-2+(-1)*x1+(-1)*x10+(-1)*x12))
 (r35:wwj x11)
 : False := by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
  (b 18 (b 9 (b 4 (b 2 XdX (b 3 jViG jViH)) (b 6 (b 5 Vwx jViL) (b 7 jq7 (b 8 xuK (l (q xvR)))))) (b 13 (b 11 (b 10 jO7 jUF) (b 12 wwZ (l jViI))) (b 15 (b 14 (l jViJ) wvA) (b 16 zfE (b 17 Fdy jMc))))) (b 27 (b 22 (b 20 (b 19 (l (q (Xm0~jVM))) Vc7) (b 21 jl0 jsM)) (b 24 (b 23 jMD XhM) (b 25 jRn (b 26 Fbz qSV)))) (b 31 (b 29 (b 28 (l jMb) xuE) (b 30 xvx XfX)) (b 33 (b 32 Xbx (l (q (jVrc~jVp)))) (b 34 zre (b 35 (l (o jVrd jVre)) (l jViN)))))))
  (d 27 (d 34 (s 4 6 10 0x85145049051145e) JJ) (d 33 (uD 0x165026) (d 34 (d 26 (d 1 (jU 3183117 0x1d999931398802780) JK) (d 1 (d 35 (d 3 (s 2 6 20 0x88c35035b20d34c31021710531d355) (d 2 (s 2 7 23 0x109e3d40f4d901a3463c40d26321025e5d1832630) (s 2 6 23 0x229254256c834d324420b1a11193530cb18))) (d 3 (jU 4264337 0x3d598d6339cf08339c698858) (d 2 (jU 4264464 0x7af31ac6738f08339d18038) (s 2 6 19 0x216104904514c5111450285184150)))) JK)) JJ)))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,r12⟩⟩,⟨⟨r13,r14⟩,⟨r15,⟨r16,r17⟩⟩⟩⟩⟩,⟨⟨⟨⟨r18,r19⟩,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩⟩,⟨⟨⟨r27,r28⟩,⟨r29,r30⟩⟩,⟨⟨r31,r32⟩,⟨r33,⟨r34,r35⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBcL {zF zH zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zl zm zo zpi zth zv zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:zmo za zh zo zy)
 (r8:wsP zth zo zg)
 (r9:(zm>=0))
 (r11:zor zm zi zk)
 (r12:zvc zl zm zth zi)
 (r13:(zy>=0))
 (r17:(zzd>=0))
 (r18:zmx zo zd zF)
 (r23:zlZ zpi za zi zm ze zh)
 (r28:(zg>=0))
 (r30:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))
 (r37:zHk zT zk zi)
 (r38:qbi zpi ze zR)
 (r44:zA8 zX zk zH za zR)
 (r45:zBK zY zo zg zl za zR)
 (r46:ztz zU zo zg zT za zR)
 (r47:zuJ zZz zo zg zyy za zR)
 (r48:zr4 zX zY)
 (r49:zqB zU zZz zY)
 (r56:(zy=zF))
 (r60:(zyy=zzd))
 (r68:(((((zX+(2*zR))-(zX%2))-zY)-(2*zR))<=zv))
 (r69:((-(((zY-(zg-zyy))+(2*zR))%2))<=zv))
 :0<=(((((((0+(1*zk))+((-1)*zl))+((-2)*zd))+(1*zo))+((-1)*(za%2)))+(5*zi))+(1*zv)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let zmx3:ℤ:=(max (za+3*0) (zmx2))
  let zdq6:ℤ:=((zX)/2)
  let zdq7:ℤ:=((zY-zg+zyy+2*zR)/2)
  let zdq8:ℤ:=((za)/2)
  exact uCkh (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zU) (x4:=zX) (x5:=zY) (x6:=zZz) (x7:=za) (x8:=zd) (x9:=zdq0) (x10:=zdq6) (x11:=zdq7) (x12:=zdq8) (x13:=zg) (x14:=zh) (x15:=zk) (x16:=zl) (x17:=zm) (x18:=zmx1) (x19:=zmx2) (x20:=zmx3) (x21:=zo) (x22:=zpi) (x23:=zth) (x24:=zv) (x25:=zy) (x26:=zyy) (x27:=zzd)
   om5
   wlh
   zas
   zaL
   zaD
   om0
   xlz
   om0
   r5
   (wnt r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   r9
   (woA r11)
   (ws1 r12)
   r13
   r17
   (om9 r18)
   (wz1 r23)
   r28
   (wyN r37)
   (zEO r38)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wj8 r47)
   (wvG r48)
   (wnT r49)
   (wjI r56)
   (wjl r60)
   (xkw r68)
   (xif r69)
   (by clear*-no;omega)
   qvT
   om8
   xd2
   (by clear * -;omega)
   qRe
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx3:ℤ:=(max (za+3*0) (zmx2))
  let zdq6:ℤ:=((zX)/2)
  let zdq7:ℤ:=((zY-zg+zyy+2*zR)/2)
  let zdq8:ℤ:=((za)/2)
  exact uCki (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zU) (x4:=zX) (x5:=zY) (x6:=zZz) (x7:=za) (x8:=zd) (x9:=zdq0) (x10:=zdq6) (x11:=zdq7) (x12:=zdq8) (x13:=zg) (x14:=zh) (x15:=zk) (x16:=zl) (x17:=zm) (x18:=zmx1) (x19:=zmx2) (x20:=zmx3) (x21:=zo) (x22:=zpi) (x23:=zth) (x24:=zv) (x25:=zy) (x26:=zyy) (x27:=zzd)
   om5
   wqp
   wlh
   zdr
   zde
   om0
   xlz
   om0
   r5
   (wnt r6)
   (om7 r7)
   (om4 r8)
   r9
   (woA r11)
   (ws1 r12)
   r13
   r17
   (om9 r18)
   (zd7 r23)
   r28
   (wyN r37)
   (wzt r38)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wj8 r47)
   (wvG r48)
   (wnT r49)
   (wjI r56)
   (wjl r60)
   (xkw r68)
   (xif r69)
   (by clear*-no;omega)
   om6
   om6
   (by clear * -;omega)
   om8
   (by clear * -;omega)
   (by clear * -;omega)
   jd7
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx3:ℤ:=(max (za+3*0) (zmx2))
  let zmx4:ℤ:=(if 0<zg then 1 else 0)
  let zdq6:ℤ:=((zX)/2)
  let zdq7:ℤ:=((zY-zg+zyy+2*zR)/2)
  let zdq8:ℤ:=((za)/2)
  exact uCkj (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zU) (x4:=zX) (x5:=zY) (x6:=zZz) (x7:=za) (x8:=zd) (x9:=zdq0) (x10:=zdq6) (x11:=zdq7) (x12:=zdq8) (x13:=zg) (x14:=zh) (x15:=zk) (x16:=zl) (x17:=zm) (x18:=zmx1) (x19:=zmx2) (x20:=zmx3) (x21:=zmx4) (x22:=zo) (x23:=zpi) (x24:=zth) (x25:=zv) (x26:=zy) (x27:=zyy) (x28:=zzd)
   om5
   wlh
   zki
   zdr
   wrT
   zde
   wrx
   om0
   xlz
   om0
   (wnt r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   r9
   (woA r11)
   (ws1 r12)
   r13
   r17
   (om9 r18)
   (zd7 r23)
   r28
   (wuc r30)
   (wyN r37)
   (wzt r38)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wj8 r47)
   (wvG r48)
   (wnT r49)
   (wjI r56)
   (wjl r60)
   (xkw r68)
   (xif r69)
   (by clear*-no;omega)
   (by clear * -;omega)
   ze9
   om8
   xd2
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx3:ℤ:=(max (za+3*1) (zmx2))
  let zdq6:ℤ:=((zX)/2)
  let zdq7:ℤ:=((zY-zg+zyy+2*zR)/2)
  let zdq8:ℤ:=((za)/2)
  exact uCkk (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zU) (x4:=zX) (x5:=zY) (x6:=zZz) (x7:=za) (x8:=zd) (x9:=zdq0) (x10:=zdq6) (x11:=zdq7) (x12:=zdq8) (x13:=zg) (x14:=zh) (x15:=zk) (x16:=zl) (x17:=zm) (x18:=zmx1) (x19:=zmx2) (x20:=zmx3) (x21:=zo) (x22:=zpi) (x23:=zth) (x24:=zv) (x25:=zy) (x26:=zyy) (x27:=zzd)
   om5
   wlh
   zfj
   wyF
   wyR
   om0
   xlz
   om0
   r5
   (wtJ r6)
   (om7 r7)
   (om4 r8)
   r9
   (wxN r11)
   (zke r12)
   r13
   r17
   (om9 r18)
   (wzG r23)
   r28
   (wsT r37)
   (wzt r38)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wj8 r47)
   (wvG r48)
   (wnT r49)
   (wjI r56)
   (wjl r60)
   (xkw r68)
   (xif r69)
   (by clear*-no;omega)
   om6
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx3:ℤ:=(max (za+3*1) (zmx2))
  let zdq6:ℤ:=((zX)/2)
  let zdq7:ℤ:=((zY-zg+zyy+2*zR)/2)
  let zdq8:ℤ:=((za)/2)
  exact uCkl (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zU) (x4:=zX) (x5:=zY) (x6:=zZz) (x7:=za) (x8:=zd) (x9:=zdq0) (x10:=zdq6) (x11:=zdq7) (x12:=zdq8) (x13:=zg) (x14:=zh) (x15:=zk) (x16:=zl) (x17:=zm) (x18:=zmx1) (x19:=zmx2) (x20:=zmx3) (x21:=zo) (x22:=zpi) (x23:=zth) (x24:=zv) (x25:=zy) (x26:=zyy) (x27:=zzd)
   om5
   wlh
   wyF
   wyR
   om0
   xlz
   om0
   r5
   (wtJ r6)
   (om7 r7)
   (om4 r8)
   r9
   (wxN r11)
   (zke r12)
   r13
   r17
   (om9 r18)
   (wzG r23)
   (wsT r37)
   (wzt r38)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wj8 r47)
   (wvG r48)
   (wnT r49)
   (wjI r56)
   (wjl r60)
   (xkw r68)
   (xif r69)
   (by clear*-no;omega)
   om6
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
private abbrev wtR:=(jU 7442834 0x1b97e305fb2983f8e99648041209e7f5c1)
private abbrev znH:=(d 38 (d 36 wtR (jU 7440787 0x335f985f2464e53ce56363230008423e7ef)) (d 36 wtR (jU 7442836 0x2f2fc60be6cb2cf6b0c99651000210479f9f)))
private abbrev zeG:=(uAB 0x9320264446214024)
private abbrev zqN:=(uA 0xa4404b)
private abbrev zae:=(uDh 0x4152420190804881)
private abbrev wvD:=(jU 9509385 0x7fc24fbacf55067195f)
private abbrev zF4:=(uAF 0x485028122100804c)
private abbrev zEI:=(jU 7408392 0x10e41530f2f005855)
private abbrev zEu:=(jU 7405970 0x1cf05fcf8130efb4444cc1093d586c278460911)
private abbrev zEA:=(jU 9572754 0x7819cbfcf05fedd333f062f3e8d313d0fdf804f6919)
private abbrev zD7:=(jU 12716436 0x13ff011c17f3805f013ec05f367000ae371996732f9c040cf63)
private abbrev zGN:=(uDh 0x4052420190804881)
private abbrev zMZ:=(uD 0x17d820)
private abbrev zva:=(jU 10586641 0x21083ff002f8805dd38890c860780006d7)
private abbrev zoL:=(uIf 0xc00060be105d33e9f4f991f6c9260f02085af)
private abbrev zeR:=(jU 7440787 0x1d99bafcc2fd2907e72b1b1901c8267cfce91f3)
private abbrev zD4:=(jU 11667984 0x123ffac0bf1805ef2e4943cc330c441c410dd7)
private abbrev zKc:=(uA 0xa6404b)
private abbrev zCZ:=(uAN 0x9af10a8)
private abbrev zCf:=(d 52 (jU 8454546 0x9e02edfe53e0260efb4442660844f560d9460911) (d 53 (d 39 (uM 0x11a0a67) zCZ) (d 40 (uM 0x11a0868) (uI 0x804a4068))))
private abbrev zzZ:=(jU 6324627 0x107e45d7e0385e4f83ee810a4011f4c258081)
private abbrev zD2:=(uFK 0x913129)
private abbrev zyZ:=(uAB 0x805741416460612a)
private abbrev zL5:=(uA 0x874169)
private abbrev zGD:=(jU 8454546 0x13c0b84f87f93bed1109982113d583609e02e618d0)
private abbrev zNp:=(uEg 0x458924174141201112202e10)
private abbrev zOe:=(jU 8426125 0x1c7f8f07a5f202e52e642e003b)
private abbrev zF0:=(jU 7377543 0xfedc8080a62f)
private abbrev zMF:=(jU 8454546 0x1fec2e53e0260efb4442660844f570d8278462950)
private abbrev zGK:=(jU 8423947 0x7f9c16038be817f83e0e193)
private abbrev zEx:=(uAQ 0x974143202052)
private abbrev zF9:=(jU 7412239 0x781317e302fca021e400fc112311c1)
private abbrev zKA:=(jU 8489363 0x9c2f77c131dee9c74a365066600f6de7050b63)
private abbrev zTE:=(jU 8454545 0xf8118bf80782fed110f941752106b4a10d1)
private abbrev zJo:=(uK6 0x9cef203b85e0800801540028a092783df082428411)
private abbrev zMi:=(uA 0xae4142)
private abbrev zSA:=(jU 7408145 0xcc135fb0bca1f900cc949443870dc7)
private abbrev zNT:=(uFa 0xa1b2fcc17c1f98018c23d4042120f0ba121)
private abbrev zOU:=(uDy 0xa45f982f8bebc80181752e1223c34f0ba121)
private abbrev zF3:=(uFa 0x148bf305f17d7900302ea5e090869e212121)
private abbrev zMH:=(jU 7375499 0x3f8701c145e0162503111f)
private abbrev qeW:=(jU 8425997 0x7fd1e0b0be405ff029a3292b)
private abbrev zVr:=(jU 7377543 0xfefc80809e33)
private abbrev zXx:=(jU 8454546 0x1ff82e13e0260efb4442660844f560d8278462951)
private abbrev zK7:=(jU 8425999 0x7fd1e0b0be405ff0299f8f92917)
private theorem wyU {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) -> False) (r:known c (follow g i true) -> False) (h:known c g):False :=
 (choose h i).elim l r
private def wdv:=tree85 d (rL8 [znH,zeG,zqN,zae,wvD,zF4,zEI,zEu,zEA] znH).get (rL8 [(uFK),((fun t=>jU (t%268435456) (t >>> 28))),(uBS),(uB6),(uad),(uGI),(uCq),(uQk),(uAN),(uAP),(uab)] (uFK)).get (uFK) 6 4 4
theorem uCk1 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30:ℤ}
 (r0:weu x20 x10)
 (r1:wdV x20 x10)
 (r2:bZx x21 x27 x10 x8)
 (r3:weu x21 x11)
 (r4:wjT x22 x20)
 (r5:wvy x22 x20 x8 x18)
 (r6:zFz x22 x20 x8 x18)
 (r7:wqK x23 x8 x22)
 (r8:weQ x17 x30 x12)
 (r9:qUV x2 x3 x13)
 (r10:zqa x17 x14)
 (r11:web x8 x15)
 (r12:0<=x8)
 (r13:0<=x18)
 (r14:wik x8 x18 x24 x28)
 (r15:wed x27 x24 x16)
 (r16:0<=x20)
 (r17:wdV x20 x27)
 (r18:wgw x10 x19)
 (r19:wgY x28)
 (r20:0<=x0)
 (r21:0<=1+(-1)*x0)
 (r22:who x24 x9 x0)
 (r23:wiS x24 x9 x0)
 (r24:wed x1 x9 x17)
 (r25:whN x24 x16 x8 x2 x11 x1)
 (r26:wdf x25 x23)
 (r27:wiF x25 x3)
 (r28:0<=x17)
 (r29:zeS x16 x20 x8 x1)
 (r30:0<=x29)
 (r31:wnn x5 x19 x8 x2)
 (r32:wki x4 x24 x16 x3 x8 x2)
 (r33:wk9 x4 x24 x16 x3 x8 x2)
 (r34:wj1 x7 x24 x16 x29 x8 x2)
 (r35:wjW x6 x5)
 (r36:wh8 x5 x6)
 (r37:wfS x4 x7 x6)
 (r38:wfS x6 x4 x7)
 (r39:qpR x17 x30)
 (r40:wh8 x17 x30)
 (r41:wed x17 x30 x12)
 (r42:0<=(-1)*x2+x3+64*x13)
 (r43:zAf x14 x26)
 (r44:0<=-1+(-2)*x9+(-4)*x15+(-1)*x2+(-1)*x3+(-6)*x26)
 (r45:bZV x14)
 (r46:bZV x3)
 (r47:(0<=-1+(-1)*x22+2*x20+x8+(-1)*x24+(-1)*x3\/0<=x22+(-2)*x20+(-1)*x8+x24+x3))
 (r48:Xgo x8 x24 x9 x16 x2)
 (r49:bZV x15)
 (r50:(0<=(-1)*x20+(-1)*x10+x8+(-1)*x15+(-1)*x24\/0<=-1+x20+x10+(-1)*x8+x15+x24))
 (r51:(0<=-1+x8+(-1)*x15+(-2)*x9+(-1)*x16+x2\/0<=(-1)*x8+x15+2*x9+x16+(-1)*x2))
 (r52:bZa x10)
 (r53:qfJ x15 x13)
 (r54:bZV x2)
 (r55:zM3 x22)
 (r56:(0<=-20+(-1)*x20+x10+x22\/0<=19+x20+(-1)*x10+(-1)*x22))
 (r57:bZV x9)
 (r58:bZa x13)
 (r59:zsL x12 x14)
 (r60:zga x13)
 : False := by
 exact Gap74.uci (jYY x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30)
  (b 30 (b 15 (b 7 (b 3 jVss (b 5 (b 4 FI7 (l (q (jVO~zMt)))) (b 6 (l (q (jVi4~jVZ))) (l (o (q (jVb~zMn)) jVst))))) (b 11 (b 9 (b 8 (l FSe) FP9) (b 10 Ftw VAU)) (b 13 (b 12 jK0 woe) (b 14 wtP FPI)))) (b 22 (b 18 (b 16 FmT (b 17 ww3 Fdj)) (b 20 (b 19 je7 xdS) (b 21 wmc ws5))) (b 26 (b 24 (b 23 jdY jBG) (b 25 jOv FVf)) (b 28 (b 27 (l jqA) Fe4) (b 29 wwZ jVsu))))) (b 45 (b 37 (b 33 (b 31 znY (b 32 jVi5 VQC)) (b 35 (b 34 FpC Vpn) (b 36 zq7 zxJ))) (b 41 (b 39 (b 38 zu9 zlT) (b 40 (l Fsv) (l FFD))) (b 43 (b 42 Fma FKX) (b 44 FCV (l (q jVi6)))))) (b 53 (b 49 (b 47 (b 46 zl5 xRX) (b 48 (l (o (q (a (a (a (zzp~woT) (v 8)) jVp) jVP)) (q (a (jVi4~jVf) (v 3))))) (l (o (q (a (zms~jVp~jVC~jVr) (v 2))) (q (a (a (a (jVA~jVf) (v 9)) jVc) jVH)))))) (b 51 (b 50 zHa (l (o (q (a (a (a (jVl~jVD) (v 8)) jVo) jVp)) (q (qFj~jVB~jVA~jVM~jVf))))) (b 52 (l (o (q (a (zms~jVo~wgb~jVr) (v 2))) (q (jVA~jVM~jV6~jVc~jVH)))) zRY))) (b 57 (b 55 (b 54 (l (o (q (jVo~jVk)) (q (qIi~jVL)))) jtL) (b 56 jVhR (l (o (q (xlx~jVl~jVB~jVO)) (q (a (a (a (k 19) jVS) jVD) jVb)))))) (b 59 (b 58 zzr zjV) (b 60 (l jVi7) (l Xa4)))))))
  (d 45 (uFK 0x90312a) (d 46 (d 7 znH (d 37 (wdv 0x2f60199a64871fc345fc705f4c4a1012a2b090ae0008c499f363c079b0b97c3238f7068bf8705f4e42a246a04aa80008c2465e563c01e6c2e4f0f4f84662fe0e2f5d54a8552a8000294ca7824331178f0044d84188ca0703e666c5ca46afe8fdf970f1bf3c7f02fcd3ef0730ef1162c732162eb5091e93d85085098e90320f1b0d492141307fff6fa644008df9f8f8f9fab9098b81010d20b0590d0805a3dd68d5b3a3ac9c85e3df8605fba33000fdb7300118838cd0704a3d134f4e65fe3c2feef271de5e34cbcfc62023d36ae71011298c24c264c361ea92314150890224d06410760a1f91a3557fff7e7e3fb05f9f3e06051bce06451bc666851be07801e27f65fd991647993ce245891653b905641e0078d87ac8cb8be3ffe25dfb3f1efd9f78fdbf78f9df7d67da141f61f69ff5802444844361e39308f840c157c27206125160c0fc591d68d5b3772e8e907c7880f9f97f0e017c3aba1b39b3a02188510d070543d5e1cba1e30162836fa7cc0bf70a12b30632970840890804e3d956007c0454000a2ed0e3fdfcbfc87832ff6227ce26791011143cc3ca1c44cf438439cf901922022271321a92328258f44d79091bce3c9038d725417d254255b82542657898ab9bea77909292120e07f859585eb900122e1c8204d450323c947762fc18b97faf8faf9ba9a9d9000008d8d93af07292120bc78a43) (wdv 0x32f489848545fc382fcea0c1c6a0caa80008e4e7848cccbcf009b617d7cc3cce1b0bfc3c0bf8f179bd180c47189c7e373607c5481253424198f1e3d71d8bfc3c17ff980c4f97c786473799c7982f251309312110d07c22e2d1ab9740919d76a1be3fe3b1fe241dd3786fae49020e06e9932663f4892048c181219cfff8c2e7f7c098778df584d8401e0ddce4f1e1b530963090b9fcea6f10a801e3ffc6173fbe04c3b9e6f9c26c200f06ee7278f0da984b18485efcadf223fc5fa60efb98e6399c279881017c17cc631a6e7182fcb188116e5c58c28a2660461eea40e7917f9f099df733a31338864f6b46c9e47125183884c985e3dd15be623fecfc981df79999994909e88081c1c3cbd250cf18785910121818590a2919a1147c6efd3fa3b847d7d9d9d97000023c23d59585919385859f847c39000211c11e0f5bba173982fe2f01a14ef33220d6200e08d99361508e0158a88108091990dc7c9f30bfe97980a77e79e5906d000208a6a6d90c42004000c848c8cc86e3e44c18f8277f7bbe907729fc7e3f3f9400698cc6e1863b3800d09209950d87943c0177cfc8f8a011c0137c79f40011d8f3e6003050cd088603ccbc13b85feef8130eeabe967007b6f380258c24626402c1eac8983fe29f3b1f8fce71fab085000cac01222420120f7fc49f75301dc67770ceae00909a0c0787a269231))) (wdv 0xe58bc041fea82c70f902e50e6240a080030079a88030810a920ac7bfd54387c81728731203004001c03cd44284085490523ffc87f482f00170e09c1c44c20191e4aa09)))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨⟨r7,r8⟩,⟨r9,r10⟩⟩,⟨⟨r11,r12⟩,⟨r13,r14⟩⟩⟩⟩,⟨⟨⟨r15,⟨r16,r17⟩⟩,⟨⟨r18,r19⟩,⟨r20,r21⟩⟩⟩,⟨⟨⟨r22,r23⟩,⟨r24,r25⟩⟩,⟨⟨r26,r27⟩,⟨r28,r29⟩⟩⟩⟩⟩,⟨⟨⟨⟨r30,⟨r31,r32⟩⟩,⟨⟨r33,r34⟩,⟨r35,r36⟩⟩⟩,⟨⟨⟨r37,r38⟩,⟨r39,r40⟩⟩,⟨⟨r41,r42⟩,⟨r43,r44⟩⟩⟩⟩,⟨⟨⟨⟨r45,r46⟩,⟨r47,r48⟩⟩,⟨⟨r49,r50⟩,⟨r51,r52⟩⟩⟩,⟨⟨⟨r53,r54⟩,⟨r55,r56⟩⟩,⟨⟨r57,r58⟩,⟨r59,r60⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def wfZ:=tree85 d (rL8 [znH,zD7,zGN,zMZ,zva,zoL,zeR,zD4,zKc,zCf,zCZ,zzZ] znH).get (rL8 [(uFK),((fun t=>jU (t%268435456) (t >>> 28))),(uZ0),(uGC),(uFs),(uNA),(uWy),(uQk),(uTR),(uar),(uAF)] (uFK)).get (uFK) 6 4 4
theorem uCk2 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30:ℤ}
 (r0:weu x20 x10)
 (r1:wdV x20 x10)
 (r2:bZx x21 x27 x10 x8)
 (r3:weu x21 x11)
 (r4:zfW x22 x20)
 (r5:wvy x22 x20 x8 x18)
 (r6:zbD x22 x20 x8 x18)
 (r7:wqK x23 x8 x22)
 (r8:weQ x17 x30 x12)
 (r9:qUV x2 x3 x13)
 (r10:zqa x17 x14)
 (r11:web x8 x15)
 (r12:0<=x8)
 (r13:0<=x18)
 (r14:wik x8 x18 x24 x28)
 (r15:wed x27 x24 x16)
 (r16:0<=x20)
 (r17:wdV x20 x27)
 (r18:wgw x10 x19)
 (r19:wgY x28)
 (r20:0<=x0)
 (r21:0<=1+(-1)*x0)
 (r22:who x24 x9 x0)
 (r23:wiS x24 x9 x0)
 (r24:wed x1 x9 x17)
 (r25:whN x24 x16 x8 x2 x11 x1)
 (r26:wdf x25 x23)
 (r27:wiF x25 x3)
 (r28:0<=x17)
 (r29:zHm x16 x20 x8 x1)
 (r30:0<=x29)
 (r31:wnn x5 x19 x8 x2)
 (r32:wki x4 x24 x16 x3 x8 x2)
 (r33:wk9 x4 x24 x16 x3 x8 x2)
 (r34:wj1 x7 x24 x16 x29 x8 x2)
 (r35:wjW x6 x5)
 (r36:wh8 x5 x6)
 (r37:wfS x4 x7 x6)
 (r38:wfS x6 x4 x7)
 (r39:qpR x17 x30)
 (r40:wh8 x17 x30)
 (r41:wed x17 x30 x12)
 (r42:0<=(-1)*x2+x3+64*x13)
 (r43:zAf x14 x26)
 (r44:0<=-1+(-2)*x9+(-4)*x15+(-1)*x2+(-1)*x3+(-6)*x26)
 (r45:bZV x14)
 (r46:bZV x3)
 (r47:bZa x13)
 (r48:bZa x10)
 (r49:zhZ x10 x27)
 (r50:bZa x4)
 (r51:bZV x15)
 (r52:xeK x17 x14)
 (r53:zsL x12 x14)
 (r54:xbj x1)
 (r55:(0<=-1+(-1)*x24+x9+(-2)*x3+(-1)*x16+x2+(-1)*x20+(-1)*x1\/0<=x24+(-1)*x9+2*x3+x16+(-1)*x2+x20+x1))
 (r56:bZV x9)
 (r57:bZV x13)
 : False := by
 exact Gap74.uci (jYY x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30)
  (b 29 (b 14 (b 7 (b 3 jVss (b 5 (b 4 FI7 (l (q (zRy~zMt)))) (b 6 (l (q (jVi4~jVZ))) (l jVsv)))) (b 10 (b 8 (l FSe) (b 9 FP9 Ftw)) (b 12 (b 11 VAU jK0) (b 13 woe wtP)))) (b 21 (b 17 (b 15 FPI (b 16 FmT ww3)) (b 19 (b 18 Fdj je7) (b 20 xdS wmc))) (b 25 (b 23 (b 22 ws5 jdY) (b 24 jBG jOv)) (b 27 (b 26 FVf (l jqA)) (b 28 Fe4 wwZ))))) (b 43 (b 36 (b 32 (b 30 jVi8 (b 31 znY jVi5)) (b 34 (b 33 VQC FpC) (b 35 Vpn zq7))) (b 39 (b 37 zxJ (b 38 zu9 zlT)) (b 41 (b 40 (l Fsv) (l FFD)) (b 42 Fma FKX)))) (b 50 (b 46 (b 44 FCV (b 45 (l (q jVi6)) zl5)) (b 48 (b 47 xRX zjV) (b 49 zRY (l (o (q (zss~jVm)) (q (jVD~jVX))))))) (b 54 (b 52 (b 51 (l jVi9) zHa) (b 53 (l XeC) (l jVi7))) (b 56 (b 55 (l (o (q (a (k 26) jVe)) (q (a qvQ (v 1))))) (l (o (q (a (a (a (a (a (a qcQ (v 9)) whD) jVr) (v 2)) jVl) jVe)) (q (a (jVf~jVC~wj3~jVc~jVH~jVS) (v 1)))))) (b 57 zzr zh8))))))
  (d 45 (uFK 0x90312a) (d 46 (d 7 znH (d 47 (wfZ 0x33062c93242aec812e0e40193ba89b32419a5e5f8c17cd9659ed61932ca2090809bcfc326328547d990ed332fc60be6493ca7c74cb248241026f3f8e98ea149766648c18b22a89a48b23062420ffc00be201771e07078890c860780006d70a18a120b079a48a25) (wfZ 0x187fa5f1017fc024a426084329024261022422120f959a35075ab66e093242c0bea8f7fe3017a17817be1c39f0ebcbd9122089902284d38633ed9038a23e88f61711ea3c47acb3da8785c23a494e9e1dfd1422103232a1b8fb4e51f68f7fe05c23d23c23eba3c1f047492012580010a565f8e8338e3e3f1c73c608f1ccf04c08235160d8fc07d77fa1f101741e03ebc803b3ca401b08112100a07cea420b9eff7be04c3b9e6f9c26c200f06ee7278f0da984b18485cfc7fd2fcc05e787ee738fc8000780fb9d181ee402c682444854311e123df7fd17e4c0efbccccccf09e880805f02fa3234ee78c0bf164404ae2e1643d6e73dffce02fdecd9b3fc80000bc05e993465cfb017c7200158b4144232e1d0f74105cf7fbdf0261de37d613610078377393c786d4c258c242d7e3fe97e602f83fb39c7e40003c07dce8c0f7201634122242a180f0823df7fd77e4c0ef85fd333333c27a202017c0be8c8d3b9e32b220257170b21eb717f45e01505e65963c8fa2924a3251741208192110a47c8754354fa177bfd4f8130ee93c27bf19e909b0889eeb61b53093484088ca86c3e752bbdfef7c09877793ec67a426c2227bad86d4c24d21022326180f5deff7be04c3bc4f7e33d21361113dd6c36a6126908111930c0791efbfebbf26077de6062e6656427a20253334b6c65644049ac866bdd4a47beffaefc981df7981899995909e88094ccd2db195910126b219af85d4c91ff30fcc0be58c63e32f18c007d252421380f98c01a123132e188fcd2c323fe61f9817cb38c7c65e31800fa4a4842701f318034246265c311f9a587fa720202789c1c24a1c131e3f))) (wfZ 0x66e1c8fe4270942f005c304c1c42c20191e107f960b2c3e40b9439890282000c01e6a200c2042a482b1eff2d161f205ca1cc480c01000700f3510a1021524148f481028122100804c042bc209)))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨r15,r16⟩⟩,⟨⟨r17,r18⟩,⟨r19,r20⟩⟩⟩,⟨⟨⟨r21,r22⟩,⟨r23,r24⟩⟩,⟨⟨r25,r26⟩,⟨r27,r28⟩⟩⟩⟩⟩,⟨⟨⟨⟨r29,⟨r30,r31⟩⟩,⟨⟨r32,r33⟩,⟨r34,r35⟩⟩⟩,⟨⟨r36,⟨r37,r38⟩⟩,⟨⟨r39,r40⟩,⟨r41,r42⟩⟩⟩⟩,⟨⟨⟨r43,⟨r44,r45⟩⟩,⟨⟨r46,r47⟩,⟨r48,r49⟩⟩⟩,⟨⟨⟨r50,r51⟩,⟨r52,r53⟩⟩,⟨⟨r54,r55⟩,⟨r56,r57⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def wnm:=tree85 d (fun i=>[zD2,zyZ,zL5,zGD].getD i zD2) (rL8 [(uA),(uAQ),((fun t=>jU (t%268435456) (t >>> 28))),(uR),(uP0),(uNA),(uWy),(uBL),(uM),(uAN)] (uA)).get (uA) 6 2 4
theorem uCk3 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30:ℤ}
 (r0:wdV x20 x10)
 (r1:bZx x21 x27 x10 x8)
 (r2:weu x21 x11)
 (r3:zfW x22 x20)
 (r4:zbD x22 x20 x8 x18)
 (r5:wdH x23 x8)
 (r6:wqK x23 x8 x22)
 (r7:weQ x17 x30 x12)
 (r8:qUV x2 x3 x13)
 (r9:zqa x17 x14)
 (r10:web x8 x15)
 (r11:0<=x8)
 (r12:0<=x18)
 (r13:wik x8 x18 x24 x28)
 (r14:wed x27 x24 x16)
 (r15:0<=x20)
 (r16:wdV x20 x27)
 (r17:wgw x10 x19)
 (r18:wgY x28)
 (r19:0<=x0)
 (r20:0<=1+(-1)*x0)
 (r21:who x24 x9 x0)
 (r22:wiS x24 x9 x0)
 (r23:wed x1 x9 x17)
 (r24:whN x24 x16 x8 x2 x11 x1)
 (r25:wdf x25 x23)
 (r26:wiF x25 x3)
 (r27:0<=x17)
 (r28:zHm x16 x20 x8 x1)
 (r29:0<=x29)
 (r30:qbX x5 x19 x8 x2)
 (r31:wki x4 x24 x16 x3 x8 x2)
 (r32:wk9 x4 x24 x16 x3 x8 x2)
 (r33:wj1 x7 x24 x16 x29 x8 x2)
 (r34:wjW x6 x5)
 (r35:wh8 x5 x6)
 (r36:wfS x4 x7 x6)
 (r37:wfS x6 x4 x7)
 (r38:qpR x17 x30)
 (r39:wh8 x17 x30)
 (r40:wed x17 x30 x12)
 (r41:0<=(-1)*x2+x3+64*x13)
 (r42:zAf x14 x26)
 (r43:0<=-1+(-2)*x9+(-4)*x15+(-1)*x2+(-1)*x3+(-6)*x26)
 (r44:bZa x13)
 (r45:bZV x14)
 (r46:bZV x15)
 (r47:(0<=-2+x8+(-1)*x15+(-1)*x24+(-1)*x9\/0<=1+(-1)*x8+x15+x24+x9))
 (r48:wyk x16 x9)
 (r49:Fb2 x23 x8 x15 x3)
 (r50:(0<=x16+x3+(-16)*x13+2*x14+4*x26+x9+2*x15\/0<=-1+(-1)*x16+(-1)*x3+16*x13+(-2)*x14+(-4)*x26+(-1)*x9+(-2)*x15))
 (r51:(0<=x2+(-32)*x13+x9+2*x15+3*x26\/0<=-1+(-1)*x2+32*x13+(-1)*x9+(-2)*x15+(-3)*x26))
 (r52:xeK x17 x14)
 (r53:qTh x17 x14 x12)
 : False := by
 exact Gap74.uci (jYY x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30)
  (ef2 qJg (l VQs) FI7 (l (q (zRy~zMt))) (l jVsv) (l (q (jVU~jVA))) (l FSe) FP9 Ftw VAU jK0 woe wtP FPI FmT ww3 Fdj je7 xdS wmc ws5 jdY jBG jOv FVf (l jqA) Fe4 wwZ jVi8 znY (l (q jVsw)) VQC FpC Vpn zq7 zxJ zu9 zlT (l Fsv) (l FFD) Fma FKX FCV (l (q jVi6)) zjV zl5 zHa (l (o (q (qJj~jVo~jVp~jVC)) (q (a (zLE~jVM~jVf) (v 9))))) jVjA (l (o (q (a (a (a qx1 (v 8)) jVo) jVP)) (q (a (jVU~jVA~jVM) (v 3))))) (l (o (q (a (a (a (a (a (a jVc (v 3)) qFY) wiA) qpt) (v 9)) whX)) (q (qgz~jVP~xqx~wiI~qeO~jVC~wiq)))) (l (o (q (a (a (a (a (v 2) (m (-32) jVL)) (v 9)) whX) xth)) (q (a (a (a (a zPx (m 32 jVL)) jVC) wiq) qKo)))) (l XeC) (l (o jVsx jVsy)))
  (wnm 0x1606081fe202fd85c00929098210c05c48500f081121209cbdccd22238056b46a99016be4e03cf11a0c6601e3ce9881ea901e788d053380f1c6f04e9d8f0ff4efbc92041c0dd3264cc7e9b24489830202e7e25f99cbff48fdc646467dc98185c08f5656864e785708f9f26262b0b2145232e1f97049f311edff477de66666784f2e040402f817d191a773c60779f222237170b01eb77a6e5ffa17ef66cd9fe400005e02f4c9a32e7d80be790206c590a211970e8bda8ce04f21727cff33bee674613388627b5a1b13c173871d0204264c322e4f988f1df97fd1df79818b9995909e88094ccd2db19f91111eb01a2f71a4f988f1df97fd1df7981899995909e88094ccd2db19f91111eb01a2f1712a379b7fe85f4cc1832e0d38b240882f4c9a3f017cf24489851090a0685ed68c6f36ffd0be9987065c1a716481105e99347e02f9e489130a212140d0bdad1fe7c80809e23070928704cbcd1202500c1dfe40bf42e00543430900cc0b90c342042840242f6ae4ac58235e1998409e7160231df2ff4774fcf9f1fe8002312640a1320409849090a0685df4b131b0bfcbfe8bf4f676763f680008c64e3ce4640404c28a484c362f3988800085e8b8108ca7098144f2ab0be3fc80b92f263f32022024e01012422111799414320204e0307c129901712328183ef608d8866410e3c6811f13fc83f1cd8b3680023916206181081433424169716362e035e25fc82f8f37173740004731737301040b21a110c0bc12021302011a0a1af8247c66205a3cfe82301d068758e341c42a34202f04a6405c48ca060f301f23ebfd411d4ba4a3d86c541a24a680918a0f0a0bcca0a19010270183d6890128060e257)
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨⟨r16,r17⟩,⟨r18,r19⟩⟩⟩,⟨⟨r20,⟨r21,r22⟩⟩,⟨⟨r23,r24⟩,⟨r25,r26⟩⟩⟩⟩⟩,⟨⟨⟨⟨r27,⟨r28,r29⟩⟩,⟨r30,⟨r31,r32⟩⟩⟩,⟨⟨r33,⟨r34,r35⟩⟩,⟨⟨r36,r37⟩,⟨r38,r39⟩⟩⟩⟩,⟨⟨⟨r40,⟨r41,r42⟩⟩,⟨⟨r43,r44⟩,⟨r45,r46⟩⟩⟩,⟨⟨r47,⟨r48,r49⟩⟩,⟨⟨r50,r51⟩,⟨r52,r53⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def wkF:=tree85 d (fun i=>[zNp,zOe,zF0,zMF,zGK].getD i zNp) (rL8 [(uFK),(uAA),(uA),((fun t=>jU (t%268435456) (t >>> 28))),(uWB),(uDb),(s 3 9 16),(s 3 8 16),(uFh),(uNA),(uWy),(uBL),(uM),(uAN),(uQk),(uI),(uOJ),(uWC)] (uFK)).get (uFK) 6 3 5
theorem uCk4 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30:ℤ}
 (r0:wdV x20 x10)
 (r1:0<=x21)
 (r2:wiO x21 x27 x10 x8)
 (r3:bZx x21 x27 x10 x8)
 (r4:weu x21 x11)
 (r5:wzr x22 x20)
 (r6:wyq x22 x20 x8 x18)
 (r7:zkP x23 x8)
 (r8:wdH x23 x22)
 (r9:wye x23 x8 x22)
 (r10:weQ x17 x30 x12)
 (r11:qUV x2 x3 x13)
 (r12:zqa x17 x14)
 (r13:web x8 x15)
 (r14:0<=x8)
 (r15:0<=1+x18)
 (r16:wik x8 x18 x24 x28)
 (r17:weQ x27 x24 x16)
 (r18:wed x27 x24 x16)
 (r19:0<=x20)
 (r20:wdV x20 x27)
 (r21:wwq x10 x19)
 (r22:wgY x28)
 (r23:0<=x0)
 (r24:0<=1+(-1)*x0)
 (r25:who x24 x9 x0)
 (r26:wiS x24 x9 x0)
 (r27:wed x1 x9 x17)
 (r28:whN x24 x16 x8 x2 x11 x1)
 (r29:wdf x25 x23)
 (r30:wiF x25 x3)
 (r31:0<=x17)
 (r32:zeS x16 x20 x8 x1)
 (r33:0<=x29)
 (r34:wnn x5 x19 x8 x2)
 (r35:wki x4 x24 x16 x3 x8 x2)
 (r36:wk9 x4 x24 x16 x3 x8 x2)
 (r37:wj1 x7 x24 x16 x29 x8 x2)
 (r38:wjW x6 x5)
 (r39:wh8 x5 x6)
 (r40:wfS x4 x7 x6)
 (r41:wfS x6 x4 x7)
 (r42:qpR x17 x30)
 (r43:wh8 x17 x30)
 (r44:wed x17 x30 x12)
 (r45:0<=(-1)*x2+x3+64*x13)
 (r46:zAf x14 x26)
 (r47:0<=-3+(-2)*x9+(-4)*x15+(-1)*x2+(-1)*x3+(-6)*x26)
 (r48:bZV x14)
 (r49:bZV x9)
 (r50:bZV x15)
 (r51:woo x21 x11)
 (r52:(0<=2+x20+x8+(-1)*x23+(-1)*x24+(-1)*x27+(-1)*x16\/0<=-3+(-1)*x20+(-1)*x8+x23+x24+x27+x16))
 (r53:(0<=2+x20+(-1)*x23+x8+(-1)*x27+(-1)*x9\/0<=-3+(-1)*x20+x23+(-1)*x8+x27+x9))
 (r54:bZa x13)
 (r55:bZV x2)
 (r56:xeK x17 x14)
 (r57:zsL x12 x14)
 : False := by
 exact Gap74.uci (jYY x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30)
  (b 29 (efd qJg zfR (l (q (a (jVW~jVm~jVB) (v 8)))) (l VQs) FI7 (l (q (xqB~zMt))) (l jVsz) (l jVjB) xAm (l VFx) FP9 Ftw VAU jK0 woe (l (q qhD)) FPI (l (q (jVX~jVp~wjk))) FmT ww3 Fdj (l (q (qLw~jVh))) xdS wmc ws5 jdY jBG jOv FVf) (b 43 (b 36 (b 32 (b 30 (l jqA) (b 31 Fe4 wwZ)) jVs0) (b 39 (b 37 FpC (b 38 Vpn zq7)) (b 41 (b 40 zxJ zu9) (b 42 zlT (l Fsv))))) (b 50 (b 46 (b 44 (l FFD) (b 45 Fma FKX)) (b 48 (b 47 FCV (l jVs1)) (b 49 zl5 zzr))) (b 54 (b 52 (b 51 zHa (l jVs2)) (b 53 (l (o (q (a (a (a (a (a FbY (v 8)) jVR) jVp) jVm) jVr)) (q (FdI~jVA~jVU~jVf~jVX~jVc)))) (l (o (q (a (a (a (FbY~jVR) (v 8)) jVm) jVC)) (q (a (FdI~jVU~jVA~jVX) (v 9))))))) (b 56 (b 55 zjV jtL) (b 57 (l XeC) (l jVi7)))))))
  (d 48 (uFK 0x90322c) (d 49 (wkF 0x2064d1ab612183fcfe02e07c202fb92002c534a2e835c1210361323cea45fef13c28d04c1de79ce7e01d7190ec11d11d0950a42502587700b75b61222330208fbfef17c31d05c23e6cb3da08d82111c15d15d0ad2590ac0ae23c6628d848c8cb8803ebfde2784da903bec2980b88c0cf4086886c001380821dc291a1ae00125232c1f0fbfcf07a5f202ff814c8b807c9384049070423e4b7146529c42272e4242464c82825622508a24301a101f8fafcfd13f3c9e70530268200a80288d070443f3882fe030cb8e18e47059059841860d42182046844281f0d29c7105cfce271399d93299348647268368281c121b867306fe01862f1e1c791c1720b9a2870d0aa083048cd088583e1a5b8b3a127dd0a146998b144408a04a641a2f0ce5fc5601e0bc002c87a51ea3ce5484a12ea708c9f71425c3f3d65648700300a4a08135160d8fffbe574f71885c0ea0b82889450343f46809a030bc842a0a190102901c1e2f) (wkF 0x19b2529c4864c1797f382fcf9e79fd104f65a25a442af2900b84f1f40704797f8f05fcc4f163644f1684f80007cccd0c9d3d9e0406c24a4650391f1c11e5fe3c17f3d858d913c5a13e0001f33343274f678101b09291940e07c581717e302f98e39e40068a4000a04b13c2287d83093fcfc60be202ff806e94a4480b84089070423f12501b43fb302020298bc1c24a20141f4c47f9f30be40b92d24640c2d6402042834201f9c4866c07c5fc702fc62cda2048e4594108b4500a840cd088563fb03509903872ad009680d6043fff9e177be04c3bc6fac26c200f06ee727930da99471a405aef5273d42a8076f11e0a6a01d9c6f5fe7d9f120efbc92041c0dd3264cc9e9124889834202d5f5ff788f45f9303bef333333c27a202017c0be8c8d3ba6302fc591211b8ba580f95e00ff70b9a7c131df733a3099c4313daf0d89e47165a04084c98623e2ffbc47aefc981df79818b9995909e88094ccd2df19591212eb01a279fd30b0bc005a68c270acfa54e91783889078483f3283ff8479f57047efb3b3b5c000047823d59585919395859f823e1c810108f785148cc8883e3fbc61e01772c96994960300e340e0e11326120fd0ff205e0017631899c7388fe120709a0f0807c7fbe32f902f788998c36a34681d111a35e894204265c2c1f27fbe005c11f140238026f8f3e80023b1e9cc1060a19a110bc7e307d7f70be961b1d92848908c9c3a4c206283c261f2432307d7f03c5fdd29d17ab860d74b02502042640261fddb265080d17fde23d77e4c0efbcc5c4cccac84f4404a66696f8cac89097580d13e0353420345ff788f5df9303bef30313332b213d1012999a5be32b22425d60344f80d491fc3e217802c2d838858402c3e5ef97e617ef4b3803dbf9c142d80e3131c110f8983d7ec2f6a4838078185c388803885070443f46809a030bd7212080c2e51)))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨r15,r16⟩⟩,⟨⟨r17,r18⟩,⟨r19,r20⟩⟩⟩,⟨⟨⟨r21,r22⟩,⟨r23,r24⟩⟩,⟨⟨r25,r26⟩,⟨r27,r28⟩⟩⟩⟩⟩,⟨⟨⟨⟨r29,⟨r30,r31⟩⟩,⟨⟨r32,r33⟩,⟨r34,r35⟩⟩⟩,⟨⟨r36,⟨r37,r38⟩⟩,⟨⟨r39,r40⟩,⟨r41,r42⟩⟩⟩⟩,⟨⟨⟨r43,⟨r44,r45⟩⟩,⟨⟨r46,r47⟩,⟨r48,r49⟩⟩⟩,⟨⟨⟨r50,r51⟩,⟨r52,r53⟩⟩,⟨⟨r54,r55⟩,⟨r56,r57⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def wjQ:=tree85 d (rL8 [zEx,zF9,zKA,zTE,zJo,zMi,zSA,zNT,zOU,zF3,zMH,qeW,zVr,zXx,zK7] zEx).get (rL8 [(uFK),(uA),((fun t=>jU (t%268435456) (t >>> 28))),(uWC),(uWD),(uCV),(uFh),(uTF),(uE4),(uar),(uGG),(uTS),(uF),(uJ),(uP),(uNA),(uOJ),(uWy),(uAN),(uAI),(uQk),(uM),(uAP),(uL),(uFs),(uZt)] (uFK)).get (uFK) 6 4 5
theorem uCk5 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30:ℤ}
 (r0:weu x20 x10)
 (r1:wdV x20 x10)
 (r2:0<=x21)
 (r3:bZx x21 x27 x10 x8)
 (r4:weu x21 x11)
 (r5:wzr x22 x20)
 (r6:ze5 x22 x20 x8 x18)
 (r7:wyq x22 x20 x8 x18)
 (r8:zkP x23 x8)
 (r9:wdH x23 x22)
 (r10:wye x23 x8 x22)
 (r11:weQ x17 x30 x12)
 (r12:qUV x2 x3 x13)
 (r13:zqa x17 x14)
 (r14:web x8 x15)
 (r15:0<=x8)
 (r16:0<=1+x18)
 (r17:wik x8 x18 x24 x28)
 (r18:wed x27 x24 x16)
 (r19:0<=x20)
 (r20:wdV x20 x27)
 (r21:wwq x10 x19)
 (r22:wgY x28)
 (r23:0<=x0)
 (r24:0<=1+(-1)*x0)
 (r25:who x24 x9 x0)
 (r26:wiS x24 x9 x0)
 (r27:wed x1 x9 x17)
 (r28:whN x24 x16 x8 x2 x11 x1)
 (r29:wdf x25 x23)
 (r30:wiF x25 x3)
 (r31:0<=x17)
 (r32:zeS x16 x20 x8 x1)
 (r33:0<=x29)
 (r34:wnn x5 x19 x8 x2)
 (r35:wki x4 x24 x16 x3 x8 x2)
 (r36:wk9 x4 x24 x16 x3 x8 x2)
 (r37:wj1 x7 x24 x16 x29 x8 x2)
 (r38:wjW x6 x5)
 (r39:wh8 x5 x6)
 (r40:wfS x4 x7 x6)
 (r41:wfS x6 x4 x7)
 (r42:qpR x17 x30)
 (r43:wh8 x17 x30)
 (r44:wed x17 x30 x12)
 (r45:0<=(-1)*x2+x3+64*x13)
 (r46:zAf x14 x26)
 (r47:0<=-3+(-2)*x9+(-4)*x15+(-1)*x2+(-1)*x3+(-6)*x26)
 (r48:bZV x14)
 (r49:bZV x15)
 (r50:wyk x16 x9)
 (r51:woo x21 x11)
 (r52:bZa x0)
 (r53:jMj x8 x15 x24)
 (r54:bZV x2)
 (r55:bZV x9)
 (r56:bZa x13)
 (r57:wgM x12)
 (r58:qCK x20 x10 x15 x1)
 (r59:zqG x17)
 (r60:(0<=x17+(-1)*x14+(-2)*x12\/0<=-1+(-1)*x17+x14+2*x12))
 (r61:(0<=-5+x17+(-3)*x14\/0<=4+(-1)*x17+3*x14))
 (r62:xeK x17 x14)
 (r63:qTh x17 x14 x12)
 : False := by
 exact Gap74.uci (jYY x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30)
  (b 32 (efg juF qJg zfR (l VQs) FI7 (l (q (xqB~zMt))) (l (q (xmi~wlS~jVA~jVZ))) (l jVsz) (l jVjB) xAm (l VFx) FP9 Ftw VAU jK0 woe (l (q qhD)) FPI FmT ww3 Fdj (l (q (qLw~jVh))) xdS wmc ws5 jdY jBG jOv FVf (l jqA) Fe4 wwZ) (b 48 (b 40 (b 36 jVs0 (b 38 (b 37 FpC Vpn) (b 39 zq7 zxJ))) (b 44 (b 42 (b 41 zu9 zlT) (b 43 (l Fsv) (l FFD))) (b 46 (b 45 Fma FKX) (b 47 FCV (l jVs1))))) (b 56 (b 52 (b 50 (b 49 zl5 zHa) (b 51 jVjA (l jVs2))) (b 54 (b 53 zMV (l (o (q (qJj~jVo~jVp)) (q (zLE~jVM~jVf))))) (b 55 jtL zzr))) (b 60 (b 58 (b 57 zjV qMF) (b 59 (l (o (q (VGr~jVo~jVe)) (q (a (VVf~jVM) (v 1))))) (l XlX))) (b 62 (b 61 (l (o (q (jVT~jVq~wgT)) (q (zXv~jVK~wgF)))) (l (o (q (wpB~jVT~qNg)) (q (a (a (k 4) jVg) qpT))))) (b 63 (l XeC) (l (o jVsx jVsy))))))))
  (d 48 (uFK 0x90312d) (d 43 (d 49 (uA 0xa1404e) (d 32 (wjQ 0x14b24e283bc0b2fcc17a79ce3f02e80469c8424f107c2247a02c388f8a08e9c810e640a902b4002332e3dc78203e151fdce23e50474f8239098504c15a0046cf1fc7840f8506e394bf30bd2c361b1d82e300448463c1c2a0e31422148b941c6d01385eef8263bcd29c74a365066600f6de7050b6308189940bc5c91419d903141c30365f982f83eb0f400c68f21078848c2121197cca07f2ff1e0bf85f8646467fc88085c5c0c8cf09bbe2424b1307092125232e1d8ba3407f2ff3c17f07f193264487e9021e3c397420484ff2449c78712424846643b174460dafd85e50fa878c0333d31c1c2d3110c1c4284c29171c50f1a2fe382fa664c79af2409189328607924225c20848482e171f08d7f70be961b1d8a1f1a1224231f0e950818a100a85ca4ca02388f9411e13c4924f0ba00013027b679fcf082821e103232a190bb1c47ca08f07e2882880da001c76d9e7f3c209867840c8cb0602f40d82f3be04c3bc17a8239a5913a001455db7cf082411642d27270bddf04c77ba7394a365066600f6de7050b6308189940b85cbe07b23f80bc23f3b367da09ec086c499702810be10816c288464c361706614c838da1c0bcbf9c17eec70cb2c87d00265a6db3c20bb2130f920e4141a190a0ebc14cbfc07c2feec70cb3487ea0932d54d1055e925e909191950cc5de0bcbf80f0bf7c6339c87d00b3adbcf10be420446502b17141c8383afa175c8721882ea0c4d9060c11420108b8245) (wjQ 0x52cc1b4141d2d62fcc17c5f5e400c0ba97023c2cf1090908465f08e28d0ccbf9c17e0fe6411c70c7b1ec318a1e522030c92152bba50d97f382fc4fae9208e04e92401ec000844f28a619242b572a85fc8ff017c23f833eb09585805f019ca8fb0fb8b1b983970b1b8b9590b292161085e81cd17e305f0fac34c34c9f1c9a20004208c57c784edfcd17e305f0fcd30d327c72688001082315f1e12b3ab3b2660c507721997f80f85fc3facb3da05d820e03f99547046212be287f2c848c8cc0742ee42f2ff01f0bf89f5967b40fb041c09eb2d3e784ef8a1fcb2123232c1c0b9c8665fe782fe1fd32679ab2810380fe62bc381024257a36e4c84908cb8742e50758301191f9608f84facc902160274cc8930618f0f2443ec7860be39a2fe705f89f5d2411c09d248049600043279447f1e162bb2a8398a680c3a51d0465fe782fe2febf260c7817d736e3c2d3d08044e1c9909212140d85c70c5a8fcb047c3fd724810b01fa6809060a00190bcf2443ec78629fc79117f9e0bf8bfafc9831e05f5c99971e1e9e84020ff1e12424281b0b8e542b2fe705fb9ed3249209629e813d0861e515c908191950bc5c506cbf80f0bf0bde079c82d890b93c2780845f55e420246543117c81b442eb20aa39))) (d 49 (uA 0xa1404e) (d 51 zMi (d 50 zEx (d 53 (uP 0x5e48810ae) (d 41 (wjQ 0x4ee0526061dcd081cba76fd51def0c5ff82e4260eecef3c1e60801e06e71d330b940ee228b0cc204685c3b17286a012fe9207ab40797f153d7cfd019be5603cbc0a03e00c1edef932ff6ecc83b9fe9dc9020e06e9932663ec88f04891831e195ba026d6680f5e4ebfdb0b9df0261dcf37df0803c1bb9c9e3f2994b1a0781753c126303e968153f658ac4203cb9be3fdb0b9df0261dd3786fac26c200f06ee7278f0da994b194840890b8742ebffb11e0bf26077de66666784f440402f817d191a773c605f8b224257172b21f479fd070178002e21823825b02088006338410e38ff6c1617c80bfe053226005464a45c20248442517a03ff988f7e6e08fdf67676b800008f047ab2b0b23270b0b3f047c390201e23de1452332230b9fe4601e001765095214200200704798384d0984c2f0071feda03e202fba401d58600f1220f84089078482e3ff42e4f8263bee674613388627b5a1b13c8e2cb461021326188b8eff5f182f880bef900cd29489217081120f0885e80bffb11e3bf26077de6062e6656427a20253334b6c6564484bac868ff8db7f9517105f202e02cf878fba008eba122141e128bec29c077303599405ffd88f1df9303bef31713332b213d1012999a5b632b22425d64347fc680bffb11e3bf26077de606266656427a20253334b6c6564484bac868ff8d3c2da77141de027b7f0e05fda8c6202ec24423e6242ac21040320150b9c05edf8605fba33001db7304158838c0c70462fe027b7f0e05fda8c62027ec2c9e628ec2104341c140bbc3f7263e74ec08c5d882049060342e49) (wjQ 0x13b8503fd0f017800b4f084e159b088c4330773cff43c05e002d342138566c22310cc1dcf7faa20bc00b00f9983e87070930c0705f714e039fe65f05f1017fc0334a522485c2044838211781ad0feec080809e3307092880505f11fecbc2f902e4b4919030959030810a0d0845fe898bf1817e503003f0448c47041c46838221781c0a0e3fca50f803e1017dc900161147c2e09081f08192120a85d7f82bb03ec52077d85301711819e8818203e3b8523435c0424a46503717b76527f28a18997805005d8991f65a24a3920e3251e130b88947000d8e1d))))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,r15⟩⟩⟩⟩,⟨⟨⟨⟨r16,r17⟩,⟨r18,r19⟩⟩,⟨⟨r20,r21⟩,⟨r22,r23⟩⟩⟩,⟨⟨⟨r24,r25⟩,⟨r26,r27⟩⟩,⟨⟨r28,r29⟩,⟨r30,r31⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r32,r33⟩,⟨r34,r35⟩⟩,⟨⟨r36,r37⟩,⟨r38,r39⟩⟩⟩,⟨⟨⟨r40,r41⟩,⟨r42,r43⟩⟩,⟨⟨r44,r45⟩,⟨r46,r47⟩⟩⟩⟩,⟨⟨⟨⟨r48,r49⟩,⟨r50,r51⟩⟩,⟨⟨r52,r53⟩,⟨r54,r55⟩⟩⟩,⟨⟨⟨r56,r57⟩,⟨r58,r59⟩⟩,⟨⟨r60,r61⟩,⟨r62,r63⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBcP {zF zH zQ zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zm zo zpi zsec zth zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:zmo za zh zo zy)
 (r8:wsP zth zo zg)
 (r9:(zm>=0))
 (r10:zoz zm zth)
 (r11:zor zm zi zk)
 (r14:(zy<=1))
 (r15:(zF>=0))
 (r16:(zF<=1))
 (r18:zmx zo zd zF)
 (r19:wsP zQ zd zg1)
 (r22:zrv zo zg za zR zth zm zQ)
 (r23:zlZ zpi za zi zm ze zh)
 (r24:wlq zpi zT)
 (r29:(zg1>=0))
 (r41:((zg>0)->(((zm+zi)-ze)<=(za+(2*zQ)))))
 (r42:(zyy>=0))
 (r44:zA8 zX zk zH za zR)
 (r46:ztz zU zo zg zT za zR)
 (r47:zuJ zZz zo zg zyy za zR)
 (r48:zr4 zX zY)
 (r49:zqB zU zZz zY)
 (r54:wkM zg1 zzd)
 (r64:(((zg1-zzd)%2)=0))
 (r86:(((zR-zT)%64)=0))
 (r89:((zg1-(zg1%4))<=zsec))
 :0<=(((((((0+(2*za))+(2*zd))+((-2)*(za%2)))+(2*zi))+(1*zR))+(1*zT))+(6*zsec)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (zth-zdq0-za))
  let zdq2:ℤ:=((1+zmx1)/2)
  let zmx3:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let zmx4:ℤ:=(max (za+3*0) (zmx3))
  let zdq5:ℤ:=((zg1-zzd)/2)
  let zdq6:ℤ:=((zR-zT)/64)
  let zdq7:ℤ:=((zg1)/4)
  let zdq8:ℤ:=((za)/2)
  exact uCk1 (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq2) (x12:=zdq5) (x13:=zdq6) (x14:=zdq7) (x15:=zdq8) (x16:=zg) (x17:=zg1) (x18:=zh) (x19:=zk) (x20:=zm) (x21:=zmx1) (x22:=zmx3) (x23:=zmx4) (x24:=zo) (x25:=zpi) (x26:=zsec) (x27:=zth) (x28:=zy) (x29:=zyy) (x30:=zzd)
   wn2
   om5
   wjO
   wjP
   zas
   zjt
   zaL
   zaD
   wyp
   zIu
   wsU
   om0
   r5
   (wnt r6)
   (om7 r7)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (om3 r14)
   r15
   (wjE r16)
   (om9 r18)
   (wku r18)
   (om1 r19)
   (wjR r22)
   (wz1 r23)
   (wjo r24)
   r29
   (zsV r41)
   r42
   (by clear*-r44;omega)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (wwh r48)
   (wsB r48)
   (wsd r49)
   (wnT r49)
   (ztE r54)
   (wpK r54)
   (zfZ r64)
   (zPh r86)
   (zhI r89)
   (by clear*-no;omega)
   zd6
   om8
   (by clear * -;omega)
   (by clear * -;omega)
   om6
   (by clear * -;omega)
   (by clear * -;omega)
   wui
   (by clear * -;omega)
   om8
   (by clear * -;omega)
   (by clear * -;omega)
   om8
   zFQ
   qZ5
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (zth-zdq0-za))
  let zdq2:ℤ:=((1+zmx1)/2)
  let zmx3:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx4:ℤ:=(max (za+3*0) (zmx3))
  let zdq5:ℤ:=((zg1-zzd)/2)
  let zdq6:ℤ:=((zR-zT)/64)
  let zdq7:ℤ:=((zg1)/4)
  let zdq8:ℤ:=((za)/2)
  exact uCk2 (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq2) (x12:=zdq5) (x13:=zdq6) (x14:=zdq7) (x15:=zdq8) (x16:=zg) (x17:=zg1) (x18:=zh) (x19:=zk) (x20:=zm) (x21:=zmx1) (x22:=zmx3) (x23:=zmx4) (x24:=zo) (x25:=zpi) (x26:=zsec) (x27:=zth) (x28:=zy) (x29:=zyy) (x30:=zzd)
   wn2
   om5
   wjO
   wjP
   zha
   zki
   zdr
   zde
   wyp
   zIu
   wsU
   om0
   r5
   (wnt r6)
   (om7 r7)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (om3 r14)
   r15
   (wjE r16)
   (om9 r18)
   (wku r18)
   (om1 r19)
   (wjR r22)
   (zd7 r23)
   (wjo r24)
   r29
   (zbB r41)
   r42
   (by clear*-r44;omega)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (wwh r48)
   (wsB r48)
   (wsd r49)
   (wnT r49)
   (ztE r54)
   (wpK r54)
   (zfZ r64)
   (zPh r86)
   (zhI r89)
   (by clear*-no;omega)
   zd6
   om8
   zFQ
   wui
   (by clear * -;omega)
   wjV
   om6
   zP2
   qZ5
   xpf
   (by clear * -;omega)
   om8
   xje
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (zth-zdq0-za))
  let zdq2:ℤ:=((1+zmx1)/2)
  let zmx3:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx4:ℤ:=(max (za+3*0) (zmx3))
  let zdq5:ℤ:=((zg1-zzd)/2)
  let zdq6:ℤ:=((zR-zT)/64)
  let zdq7:ℤ:=((zg1)/4)
  let zdq8:ℤ:=((za)/2)
  exact uCk3 (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq2) (x12:=zdq5) (x13:=zdq6) (x14:=zdq7) (x15:=zdq8) (x16:=zg) (x17:=zg1) (x18:=zh) (x19:=zk) (x20:=zm) (x21:=zmx1) (x22:=zmx3) (x23:=zmx4) (x24:=zo) (x25:=zpi) (x26:=zsec) (x27:=zth) (x28:=zy) (x29:=zyy) (x30:=zzd)
   om5
   wjO
   wjP
   zha
   zdr
   wrT
   zde
   wyp
   zIu
   wsU
   om0
   r5
   (wnt r6)
   (om7 r7)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (om3 r14)
   r15
   (wjE r16)
   (om9 r18)
   (wku r18)
   (om1 r19)
   (wjR r22)
   (zd7 r23)
   (wjo r24)
   r29
   (zbB r41)
   r42
   (by clear*-r44;omega)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (wwh r48)
   (wsB r48)
   (wsd r49)
   (wnT r49)
   (ztE r54)
   (wpK r54)
   (zfZ r64)
   (zPh r86)
   (zhI r89)
   (by clear*-no;omega)
   zFQ
   zd6
   om6
   (by clear * -;omega)
   zg4
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   zP2
   xpk
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (zth-zdq0-za))
  let zdq2:ℤ:=((1+zmx1)/2)
  let zmx3:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx4:ℤ:=(max (za+3*1) (zmx3))
  let zdq5:ℤ:=((zg1-zzd)/2)
  let zdq6:ℤ:=((zR-zT)/64)
  let zdq7:ℤ:=((zg1)/4)
  let zdq8:ℤ:=((za)/2)
  exact uCk4 (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq2) (x12:=zdq5) (x13:=zdq6) (x14:=zdq7) (x15:=zdq8) (x16:=zg) (x17:=zg1) (x18:=zh) (x19:=zk) (x20:=zm) (x21:=zmx1) (x22:=zmx3) (x23:=zmx4) (x24:=zo) (x25:=zpi) (x26:=zsec) (x27:=zth) (x28:=zy) (x29:=zyy) (x30:=zzd)
   om5
   wog
   wnx
   wjO
   wjP
   zbn
   wyF
   zlV
   zj4
   wyR
   wyp
   zIu
   wsU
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
   (om9 r18)
   (wku r18)
   (om1 r19)
   (wjR r22)
   (wzG r23)
   (wjo r24)
   r29
   (wws r41)
   r42
   (by clear*-r44;omega)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (wwh r48)
   (wsB r48)
   (wsd r49)
   (wnT r49)
   (ztE r54)
   (wpK r54)
   (zfZ r64)
   (zPh r86)
   (zhI r89)
   (by clear*-no;omega)
   zd6
   om8
   om6
   wy4
   (by clear * -;omega)
   (by clear * -;omega)
   zFQ
   om8
   zP2
   qZ5
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (zth-zdq0-za))
  let zdq2:ℤ:=((1+zmx1)/2)
  let zmx3:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx4:ℤ:=(max (za+3*1) (zmx3))
  let zdq5:ℤ:=((zg1-zzd)/2)
  let zdq6:ℤ:=((zR-zT)/64)
  let zdq7:ℤ:=((zg1)/4)
  let zdq8:ℤ:=((za)/2)
  exact uCk5 (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq2) (x12:=zdq5) (x13:=zdq6) (x14:=zdq7) (x15:=zdq8) (x16:=zg) (x17:=zg1) (x18:=zh) (x19:=zk) (x20:=zm) (x21:=zmx1) (x22:=zmx3) (x23:=zmx4) (x24:=zo) (x25:=zpi) (x26:=zsec) (x27:=zth) (x28:=zy) (x29:=zyy) (x30:=zzd)
   wn2
   om5
   wog
   wjO
   wjP
   zbn
   zfj
   wyF
   zlV
   zj4
   wyR
   wyp
   zIu
   wsU
   om0
   r5
   (wtJ r6)
   (om7 r7)
   (om1 r8)
   r9
   (wiM r10)
   (wxN r11)
   (om3 r14)
   r15
   (wjE r16)
   (om9 r18)
   (wku r18)
   (om1 r19)
   (wjR r22)
   (wzG r23)
   (wjo r24)
   r29
   (wws r41)
   r42
   (by clear*-r44;omega)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (wwh r48)
   (wsB r48)
   (wsd r49)
   (wnT r49)
   (ztE r54)
   (wpK r54)
   (zfZ r64)
   (zPh r86)
   (zhI r89)
   (by clear*-no;omega)
   zd6
   om6
   zg4
   wy4
   wjV
   xic
   om8
   om8
   zFQ
   zqu
   xcH
   zZo
   (by clear * -;omega)
   (by clear * -;omega)
   zP2
   xpk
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
private abbrev zkB:=(s 4 6 7 0x239d85d7410)
private abbrev zdh:=(uOw 0x301364d183078c9895)
private abbrev zEL:=(s 3 6 12 0x91150f20b20828d251)
private abbrev zZw:=(uKB 0x4422510922469897)
private abbrev zM7:=(uB6 0x1110a3464512260e12b1)
private abbrev zkT:=(s 3 7 15 0x1861416266040204d42e4300a29)
private abbrev zUS:=(jU 4262412 0x1e9c5c9ccc015c5c00b)
private abbrev zhY:=(jU 4262287 0x7bbdb65cd376007de9660d)
private abbrev zSv:=(uD 0x179030)
private abbrev zEP:=(uEg 0x814e40101546424040121542)
private abbrev qkg:=(s 3 7 19 0x10a0c040451934480408491912040286a2)
private abbrev zJy:=(uDl 0x7cf4d19347e1e6001d5e319c082fa)
private abbrev zMk:=(uBb 0x206c0601990444338d042e0)
private abbrev zE8:=(uAC 0x8380804544234760f362)
private abbrev qtS:=(uEg 0xb3309036422434321a3911a0)
private abbrev zXM:=(uFI 0x6641815484ca124164ca2)
private abbrev zQU:=(uBb 0x206c060184c882260d042e0)
private abbrev zyU:=(uDf 0x3e82b)
private abbrev zT3:=(uDf 0x3d86b)
private abbrev qbO:=(uOw 0x21ad4e888902059610)
private abbrev zXp:=(uFI 0x970e0a04a88b26204e713)
private abbrev qpq:=(jU 3185291 0x3d394739ceb384af0)
private abbrev qgw:=(uBH 0x3049a4814b2)
private abbrev zO2:=(uAQ 0x895220292a67)
private abbrev zYP:=(uCc 0xa33d52040a1520)
private abbrev zMO:=(uBa 0x23d)
private abbrev zJH:=(uP 0x407e9d5af)
private abbrev zV2:=(uBa 0x23c)
private abbrev zMJ:=(d 12 zV2 (d 40 (uNf 0xf3f01063100a6ae3f1c667) (uA6 0x9f0d01042450a120491b34e4d0ac)))
private abbrev qpL:=(uA6 0x990a22042549a2410d120470d523)
private abbrev qm7:=(uA6 0x8f0e42042549a2410d120470d523)
private abbrev qoY:=(uA6 0x8b026a042549a2410d120470d523)
private abbrev qd7:=(uA6 0x87027a042549a2410d120470d523)
private abbrev zWC:=(uL6 0x70e1e9e1128e5077284ddcaf3)
private abbrev zHj:=(uNf 0x74f4f6909d389ba0162eae3)
private abbrev qng:=(uAC 0x50444a22872020282a20)
private abbrev zGA:=(uBa 0x25c)
private abbrev zJC:=(uW 0x924d412544202024432a20)
private abbrev zGg:=(uR 0x814080264226273520)
private abbrev zWM:=(d 40 (d 15 (d 65 (d 13 zMO (d 53 qbO zXp)) (jU 3185292 0x7a70cc739ceb094bf0)) zGA) zGg)
private abbrev zHp:=(d 10 (d 12 (d 68 (d 15 zGA (d 11 zyU zJC)) (d 14 zV2 (d 71 (d 40 zHj zGg) (d 15 zGA (uNf 0x1ebdd4414152549ba94bf0))))) zWM) (d 12 (d 68 (d 15 zGA (d 11 zyU zJC)) (d 14 zV2 (d 71 (d 40 zHj zGg) (d 15 zGA (uYK 0xf6dd9089944ea475533))))) zWM))
private abbrev zG6:=(uL 0x2469)
private abbrev zow:=(jU 4266636 0x3c687c00134cb4c020b3)
private abbrev zuT:=(jU 3185546 0x1ed789492a4ad1877)
private abbrev zx2:=(jU 4266897 0x7d9ef38a1a25a60001847cb4c020b3)
private abbrev zBj:=(d 138 zuT zx2)
private abbrev qek:=(d 138 (d 45 (uL 0x3e6d) zuT) zx2)
private abbrev zzC:=(d 138 (d 45 (s 6 8 13 0x754341898f44418a424447834e) zuT) zx2)
private abbrev zqo:=(uMD 0x787ffbd239a7a6000191f1c34c020b3)
private abbrev zAn:=(uYQ 0x783e20a20e2922a2e)
private abbrev zqd:=(d 15 zow zx2)
private abbrev qd8:=(uAA 0x58802135332121)
private abbrev zHB:=(d 45 qd8 (d 138 zuT zqd))
private abbrev qdZ:=(d 45 (uBH 0x2bc042d5232) zuT)
private abbrev zHI:=(s 3 6 11 0x20954364868af79ab)
private abbrev qeP:=(uDa 0x19828d5a04c91ba02449120)
private abbrev zUe:=(s 2 6 11 0x1114441044c8841d0)
private abbrev zwn:=(s 3 4 2 0x8e)
private abbrev zDz:=(s 2 5 13 0x18810842c255210f0)
private abbrev zAj:=(s 2 5 13 0x18810842c254290f0)
private theorem zwW {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) -> False) (r:known c (follow g i true) -> False) (h:known c g):False :=
 (choose h i).elim l r
private def wcZ:=tree85 d (rL8 [zkB,zdh,zEL,zZw,zM7,zkT,zUS,zhY] zkB).get (rL8 [(uD),(s 3 6 9),(uB6),(s 4 7 8),(s 3 6 8),((fun t=>jU (t%268435456) (t >>> 28))),(s 3 7 17),(s 2 8 22),(s 4 7 5),(s 3 7 14),(s 3 6 15),(s 2 8 23),(s 3 7 11),(s 3 6 14),(s 3 6 13),(s 3 7 13),(s 3 8 14),(s 3 6 18),(s 3 5 13),(s 3 8 16),(s 2 6 17),(s 3 5 12)] (uD)).get (uD) 6 3 5
theorem uCnM {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24:ℤ}
 (r0:weQ x4 x14 x5)
 (r1:wdV x14 x6)
 (r2:wpb x15 x14 x22)
 (r3:wk6 x15 x14 x22)
 (r4:wjT x16 x14)
 (r5:zFz x16 x14 x4 x11)
 (r6:wqK x17 x4 x16)
 (r7:woR x18 x24 x0 x10 x1)
 (r8:we7 x3 x8)
 (r9:web x4 x7)
 (r10:xcN x14 x4 x5)
 (r11:0<=x4)
 (r12:0<=x11)
 (r13:wik x4 x11 x19 x23)
 (r14:weQ x22 x19 x9)
 (r15:wed x22 x19 x9)
 (r16:0<=x14)
 (r17:wgw x6 x12)
 (r18:wdf x13 x15)
 (r19:wgY x23)
 (r20:0<=x24)
 (r21:wdf x20 x17)
 (r22:wiF x20 x1)
 (r23:wkO x21 x18)
 (r24:0<=x9)
 (r25:wnn x2 x12 x4 x0)
 (r26:wqo x2 x12 x4 x0)
 (r27:wlJ x3 x19 x9 x13 x4 x0)
 (r28:wjW x2 x3)
 (r29:wh8 x2 x3)
 (r30:wdf x9 x10)
 (r31:zjT x13 x21 x19)
 (r32:wdV x3 x8)
 (r33:0<=-1+(-1)*x12+x21+x4+(-4)*x7)
 (r34:bZV x7)
 (r35:(0<=x0+2*x7\/0<=-1+(-1)*x0+(-2)*x7))
 (r36:(0<=x8+x0+2*x7\/0<=-1+(-1)*x8+(-1)*x0+(-2)*x7))
 (r37:(0<=-1+(-1)*x16+x14+(-3)*x1\/0<=x16+(-1)*x14+3*x1))
 (r38:(0<=-1+x4+x14+x5+(-2)*x7+(-1)*x12+x2+2*x0\/0<=(-1)*x4+(-1)*x14+(-1)*x5+2*x7+x12+(-1)*x2+(-2)*x0))
 (r39:(0<=-1+(-1)*x6+(-1)*x7+x9+(-1)*x0+(-1)*x8\/0<=x6+x7+(-1)*x9+x0+x8))
 (r40:je0 x4 x7 x0)
 : False := by
 exact Gap74.uci (jYA x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24)
  (efp (l (q (a (a (v 4) jVq) wkw))) (l (q (jVq~wkI))) (l (q (jVM~wiI~jVO))) (l (o zC3 (q (jVo~wiA~jVb)))) (l (q (jVc~zZp))) (l (o (q (jVr~zDO)) (q (a (a (jVr~wiA) (v 4)) jVJ)))) (l jV3S) (l (o (q (jVn~jVp~jVj)) (q (jVn~jVD~jVe)))) (l (q (a (v 3) wgA))) (l jVj6) (l (o zUs (o (q (a (v 4) jVq)) (q (jVY~jVK~wlU))))) (l jsh) zHd (l (q jV3T)) (l jV3U) (l jV3V) zdm (l jVj7) (l (q (jVk~jVM))) qSE wyf (l xZS) (l (q (qNb~wrt))) (l jVnI) zpv (l (q (jV7~jVN~wkl~zuF))) (l (q (jV8~jVI~wi6~zkY))) (l (q (wj3~jVi~wgb~jVL~wkl~zuF))) (l (o (q zG0) jzP)) (l (o (q jVH) (q jVP))) (l jVj8) (l (q (jVk~wrk~jVi))) (l (q (jVP~wf8))) (l (q (a (a (zTe~jVW) (v 4)) qQF))) qTZ (l (o (q (a (v 0) wi5)) (q (jqu~wiD)))) (l (o (q (a (a (v 8) (v 0)) wi5)) (q (zj1~jVj~wiD)))) (l (o (q (qgz~jVK~zrc)) (q (Xlh~wng)))) (l (o (q (a (a (a (a (a (qLQ~jVK) (v 5)) wiD) jVN) (v 2)) wgv)) (q (jVY~jVq~jVE~wi5~jVI~jVH~wgK)))) (l (o (q (a (a (a (qTx~jVF) (v 9)) jVj) jVA)) (q (a (a (a (a (v 6) (v 7)) jVC) (v 0)) (v 8))))) (l (o (q (a (qLQ~jVF) (v 0))) (q (a (a jVY (v 7)) jVj)))))
  (d 34 (uD 0x1590a9) (d 23 (wcZ 0x4674e5c32511e2e044e06124160b17c122679072e48184ee20a442492903c440e1f9020e1404c9204654812320a0b9128894a907ac481c1e09) (wcZ 0x8ce834e2838a0c9828665c5b2e2747b003a906909802c1042650222fc87a3051eef4d9734dd801f48346b300582084c90425ef779ecb9a6ec00fb71ecc01608213220f97f66882d90529e843c0faf20d112a420b20825034b051dd220544249208282051d260a33c122679072e48184ee070a1863142c9b040416a0e5230105aa0d53d461429332181626141216060181b46204160181b410827c7bace538c003d6d58007a4104463c1d2facea0e842719b212941e8aa411978b433f4a07e208822e2284e4e82040890385f41d611d2c248a6d30420c54418da348371f16c80c3a74c283250a6110619032359035341a4931180c0721ca14c44316068ec83a78c313234177f4e60f98940251d0a0f04497020102d3a94038177f21c542a420b20825034b051dc298104502ca41240d20a257055bc41a290924105040a3a4c14670c3860ab2727160043180701c1d0404420404223058701c1d05410b97e54c2850b1134ca24b0eac4208325a20b2bc313262c4cb06a78cb0624cc8309e14e60f98940251f49c9c640512701c070745050a850505841a1c07854a42c3fc356cd6222f1b344234842a086bd390411194094bc70c1524a4a34058a300a0282a185c2a18442090a0282a802c161ffdacbc467180094b78c0038502088c903e5feb971bc98dec0060a403e6054e082132410979029594102980a9410484090820ad183c6e5f)))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,r16⟩,⟨r17,⟨r18,r19⟩⟩⟩⟩⟩,⟨⟨⟨⟨r20,r21⟩,⟨r22,⟨r23,r24⟩⟩⟩,⟨⟨r25,r26⟩,⟨r27,⟨r28,r29⟩⟩⟩⟩,⟨⟨⟨r30,r31⟩,⟨r32,⟨r33,r34⟩⟩⟩,⟨⟨r35,⟨r36,r37⟩⟩,⟨r38,⟨r39,r40⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def whl:=tree85 d (rL8 [zSv,zEP,qkg,zJy,zMk,zE8,qtS,zXM,zQU] zSv).get (rL8 [(s 4 6 8),(uEg),(uAB),(s 3 8 18),(s 3 6 18),(uZO),(uCc),(uBO),((fun t=>jU (t%268435456) (t >>> 28))),(s 3 6 14),(s 3 7 17),(uL7),(uAk),(uBk),(s 3 8 17),(uFI),(uAw),(uBb),(uKC),(uCb),(uIC),(s 3 7 16),(uDl),(uIA),(uPi),(uAC)] (s 4 6 8)).get (s 4 6 8) 6 4 5
theorem uCnN {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ℤ}
 (r0:xso x5 x16 x7)
 (r1:wed x5 x16 x7)
 (r2:wdV x16 x8)
 (r3:0<=x17)
 (r4:wpb x17 x16 x25)
 (r5:wk6 x17 x16 x25)
 (r6:zfW x18 x16)
 (r7:wvy x18 x16 x5 x13)
 (r8:zbD x18 x16 x5 x13)
 (r9:wdH x19 x5)
 (r10:wdH x19 x18)
 (r11:wqK x19 x5 x18)
 (r12:woR x20 x27 x1 x12 x2)
 (r13:xJ0 x12 x21)
 (r14:wqA x12 x21)
 (r15:we7 x4 x10)
 (r16:web x5 x9)
 (r17:0<=x5)
 (r18:0<=x13)
 (r19:wik x5 x13 x22 x26)
 (r20:weQ x25 x22 x11)
 (r21:wed x25 x22 x11)
 (r22:0<=x16)
 (r23:wgw x8 x14)
 (r24:wdf x15 x17)
 (r25:wgY x26)
 (r26:0<=x27)
 (r27:who x22 x6 x0)
 (r28:wiS x22 x6 x0)
 (r29:wdf x23 x19)
 (r30:wiF x23 x2)
 (r31:wkO x24 x20)
 (r32:0<=x11)
 (r33:wdH x0 x21)
 (r34:wdf x0 x21)
 (r35:wnn x3 x14 x5 x1)
 (r36:wqo x3 x14 x5 x1)
 (r37:wlJ x4 x22 x11 x15 x5 x1)
 (r38:wmP x4 x22 x11 x15 x5 x1)
 (r39:wjW x3 x4)
 (r40:wh8 x3 x4)
 (r41:wdH x11 x12)
 (r42:wdf x11 x12)
 (r43:zjT x15 x24 x22)
 (r44:zRG x24 x15 x22)
 (r45:wdV x4 x10)
 (r46:0<=-1+(-1)*x14+x24+x5+(-4)*x9)
 (r47:zvb x5 x7 x9)
 (r48:bZV x9)
 (r49:(0<=x5+2*x16+(-1)*x7+(-1)*x8+(-1)*x18+(-1)*x13\/0<=-1+(-1)*x5+(-2)*x16+x7+x8+x18+x13))
 (r50:(0<=-1+x16+x7+x10+x9+(-1)*x22+x6+(-1)*x11+x21+x1\/0<=(-1)*x16+(-1)*x7+(-1)*x10+(-1)*x9+x22+(-1)*x6+x11+(-1)*x21+(-1)*x1))
 (r51:(0<=x8+(-1)*x6+(-1)*x21+x4+x1+(-1)*x10+2*x9\/0<=-1+(-1)*x8+x6+x21+(-1)*x4+(-1)*x1+x10+(-2)*x9))
 (r52:(0<=-1+x16+x7+x1\/0<=(-1)*x16+(-1)*x7+(-1)*x1))
 : False := by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
  (ef1 (l jV5q) (l jV5r) FeH wwZ (l (q (VY4~jVv))) jVj9 (l (q (qhD~zlh))) (l (q (jVZ~wjk~jVE~jVL))) (l (o (q (qCJ~zeU)) (q (a (a (jVn~wiR) (v 5)) jVk)))) (l (q (jVh~jVE))) VQ7 (l (o (q (a jVi (v 5))) VK2)) (l (o (q (jVl~jVm~jVe)) (q (jVl~jVN~jVH)))) (l (o xzl (q jVW))) (l (o xzl zpZ)) (l (q (a (v 4) wfP))) (l jVj3) xHz wzS (l (q (jVE~jVk~woi~jVV))) (l jVvI) (l jVkC) zec (l jVom) (l jVj4) xLl zfE (l jV5s) (l jV5t) (l (q (jVR~jVh))) Vq2 (l (o zgh (q (jVp~jVS)))) zHd (l (q (a (v 0) jVx))) (l (q (jVj~jVW))) (l (q (wj3~jVq~wlU~wrt))) (l (q (whD~jVK~wkw~zef))) (l jV5u) (l jV5v) (l (o (q zs6) (q (v 3)))) (l (o (q jVP) (q jVY))) (l jys) VUB (l jV5w) (l jV5x) (l (q (jVY~wgg))) (l (q jV5y)) (l (o (q (zEw~jVF~jVC)) (q (a (a jVE (v 7)) (v 9))))) zzr (l (o (q (a (a (a (a (a (v 5) wiR) jVF) jVA) jVn) jVk)) (q (a (a (a (a (zTT~wjk) (v 7)) (v 8)) jVZ) jVL)))) (l (o (q (a (a (a (a (a (a (a (a qkQ (v 7)) jVB) (v 9)) jVb) (v 6)) jVJ) jVW) (v 1))) (q (XcR~jVD~jVC~jVO~jVQ~jVG~jVx~jVe)))) (l (o (q (a (a (a (a (a (a (v 8) jVQ) jVx) (v 4)) (v 1)) jVD) jV6)) (q (a (a (a (a (a (a zj1 (v 6)) jVW) jVY) jVe) jVB) wgb)))) (l (o (q (a (a qkQ (v 7)) (v 1))) (q (XcR~jVe)))))
  (d 47 (whl 0x18c581f102de3e16769f6160404b6862fdd81127206640c4342014a3b0c021a4a020080aa361a00932880883c7e58d66386c0a720080aa320a0a0090aa10301f60981010b44d35021038dc57ec7d3cc00bcd5e7cc8787c3e3068be081e5d6b50440c070506708520808c81841017c0fa862208c09149188490129904e71aa4120d939038102915291628525014a99404bdd192a10483f810138554046c142080ba050229209a2212b59a4a8288301f040f2eb5a82206038221) (d 5 (whl 0x306638f8c162109a10484d04040204a42625420428050d4411df9af2ad29928f8f6001e4e5a59878238a082142412a3d0ca428a4d881361125d81865629a06c9c7d9352921c631f8d012bacc674e981db7e9e147084e95842bf20309a0d0651e768a07d78d2bc09d0002d1a3f2082241a0e23be3058851b05022aa15a0080ab47589a0a0090ab5044ef0e0404a909a01035857428050d640e57a73972772c9a60fc212cca0bf87c28992830c5078508eeaaf8c1621c721e0cce478c0303a5836c2c0343a53d0113bc0f01806320888c0180d510c1600c86a81a00494f86c1408cc46880202a3082803023600f1fb28d8a141228181404a106410113188650719ed9a75d8ab09301178e5c0c248381b477d38c1a2d8ac10426301011464d1201021240262552040286a20967c921a280e71c91514f2e5c506a7281326881845090448f8483004246c876a1fa8a640b4bc270180a15a2ac824022a84c00bc789ab26e3f4f9c212f889c97c23f2592828c50804c8fa280bc5f385e272d276d7b49c4082d014e67248004ec271179125d03108cc8748f39cb93b8fc326982f3842599419f0a264a0c3142014a3e1b05021a13119a020080a8d200c08d80410e5881867402056023234a04024561032de2e19d0081581169408062102affa280ac0a0b229020058239a0110184d0803c8eeb26ac4128b0201a2110a2a104182184048d239a844ee4282c103444452a2228c8145a0cb7d8a141228181404a106410113287650719ed9a75d8ab09301277e5c0c248381b47353b4501c3cf0e249397a4d4291b009d5960717d545e75497a1a5a863c04edc0c248381b479da2821e080b10222ab441051a840c4e49503caeaa38a90c2828a90a104953aa0aa7825f) (whl 0x30643560ebc39106ca67cf889b77ea810246441e47e6f1d25a2d73887336f16504089900751ec5c7894947f08413200814e2fa11894e028090804c8fc0c0a2a51e42a48040490e8280a2600f1f9cb0771292149da10afc60061341a0ca3ced14075cf10f9b874e44080a2bc80c248401e478380804143442b60f3620533e11d88993a2874e443c0a2bc540631ec5c7894947f08413200813e31a11894e028090804c8fc0c0a2a51e42a4804047108280a2600f1f8217)))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨r16,⟨r17,r18⟩⟩⟩,⟨⟨r19,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,r25⟩⟩⟩⟩⟩,⟨⟨⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨r30,r31⟩⟩⟩,⟨⟨r32,⟨r33,r34⟩⟩,⟨⟨r35,r36⟩,⟨r37,r38⟩⟩⟩⟩,⟨⟨⟨r39,⟨r40,r41⟩⟩,⟨⟨r42,r43⟩,⟨r44,r45⟩⟩⟩,⟨⟨r46,⟨r47,r48⟩⟩,⟨⟨r49,r50⟩,⟨r51,r52⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def wiP:=tree85 d (rL8 [zyU,zT3,qbO,zXp,qpq,qgw,zO2,zYP,zMO,zJH,zMJ,qpL,qm7,qoY,qd7,zWC,zHj,qng,zHp,zG6,zow,zBj,zuT,zx2,qek,zzC,zqo,zAn,zqd,qd8,zHB,qdZ,zHI,zGA,zJC,zV2,qeP] zyU).get (rL8 [(uD),(uAA),(uKB),(s 3 6 16),(uA6),(uB6),(uR),(s 3 6 18),(uDa),(uBk),(uDb),((fun t=>jU (t%268435456) (t >>> 28))),(uAZ),(uBb),(uU1),(uW),(uAk),(uEg),(uLg),(s 4 6 12),(uKe),(uVB),(uNh),(uSU),(uMJ),(uR5),(uY5),(uKp),(uFz),(uJT),(uL),(uYO),(uSG),(uBm),(uNj),(uF5),(uOD),(uZf),(uFL),(uEm),(uPk),(uEC),(uII),(uFs),(s 7 9 7),(uNn),(uDM),(uK),(uCS),(uMC),(uSY),(uYR),(uE),(uIG),(s 5 6 6),(uHT),(uKq),(s 4 7 22),(uHf),(uMO),(uKf),(uYN),(uBH),(uGj),(s 4 6 13),(uNf),(uHS),(uL6),(s 3 6 14),(uEA),(uKk),(uAw),(uUp),(uBV),(uBP),(uEH)] (uD)).get (uD) 8 6 7
theorem uCnO {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26:ℤ}
 (r0:xso x5 x16 x7)
 (r1:wed x5 x16 x7)
 (r2:weu x16 x8)
 (r3:wdV x16 x8)
 (r4:zfW x17 x16)
 (r5:wvy x17 x16 x5 x13)
 (r6:zbD x17 x16 x5 x13)
 (r7:wdH x18 x5)
 (r8:wdH x18 x17)
 (r9:wqK x18 x5 x17)
 (r10:woR x19 x26 x1 x12 x2)
 (r11:wqA x11 x20)
 (r12:wpJ x12 x21)
 (r13:(0<=(-1)*x12\/0<=1+(-1)*x21))
 (r14:xJ0 x12 x21)
 (r15:wqA x12 x21)
 (r16:we7 x4 x10)
 (r17:web x4 x10)
 (r18:web x5 x9)
 (r19:0<=x5)
 (r20:0<=x13)
 (r21:wik x5 x13 x22 x25)
 (r22:0<=x16)
 (r23:wgw x8 x14)
 (r24:wgY x25)
 (r25:0<=x26)
 (r26:who x22 x6 x0)
 (r27:wiS x22 x6 x0)
 (r28:wdf x23 x18)
 (r29:wiF x23 x2)
 (r30:wkO x24 x19)
 (r31:0<=x11)
 (r32:wdH x25 x20)
 (r33:wdf x25 x20)
 (r34:wdH x0 x21)
 (r35:wdf x0 x21)
 (r36:qbX x3 x14 x5 x1)
 (r37:qvm x3 x14 x5 x1)
 (r38:wlJ x4 x22 x11 x15 x5 x1)
 (r39:wmP x4 x22 x11 x15 x5 x1)
 (r40:wjW x3 x4)
 (r41:wh8 x3 x4)
 (r42:wdH x11 x12)
 (r43:wdf x11 x12)
 (r44:zjT x15 x24 x22)
 (r45:zRG x24 x15 x22)
 (r46:wdV x4 x10)
 (r47:0<=-1+(-1)*x14+x24+x5+(-4)*x9)
 (r48:bZV x9)
 (r49:bZa x7)
 (r50:bZa x3)
 (r51:bZa x1)
 (r52:wwj x10)
 (r53:bZV x6)
 (r54:zmD x19)
 (r55:wj2 x1)
 (r56:zmD x10)
 (r57:zMg x19)
 (r58:(0<=x2+(-1)*x5+x9+x18\/0<=-1+(-1)*x2+x5+(-1)*x9+(-1)*x18))
 (r59:(0<=2*x2+(-1)*x5+2*x9+x18\/0<=-1+(-2)*x2+x5+(-2)*x9+(-1)*x18))
 (r60:wqL x1)
 (r61:zMg x10)
 (r62:wv9 x1)
 (r63:qwK x10)
 (r64:wsR x1)
 (r65:(0<=-1+x1+x4+x5+(-1)*x6+(-1)*x7+(-1)*x10\/0<=(-1)*x1+(-1)*x4+(-1)*x5+x6+x7+x10))
 (r66:bZV x15)
 (r67:bZa x22)
 (r68:bZa x6)
 (r69:qSY x10)
 (r70:zvJ x1)
 (r71:(0<=x1+x6+2*x9+x10+(-1)*x11+(-1)*x22\/0<=-1+(-1)*x1+(-1)*x6+(-2)*x9+(-1)*x10+x11+x22))
 (r72:bZa x8)
 (r73:bZV x7)
 (r74:wwj x1)
 (r75:zh1 x3)
 (r76:qSY x2)
 (r77:wgM x6)
 (r78:zmD x1)
 (r79:zmD x7)
 (r80:(0<=-1+x1+x5+(-1)*x6+(-1)*x8+(-2)*x9+x24\/0<=(-1)*x1+(-1)*x5+x6+x8+2*x9+(-1)*x24))
 (r81:bZV x10)
 (r82:wv9 x8)
 (r83:qa8 x3)
 (r84:zoZ x14)
 (r85:wgM x13)
 (r86:bZa x13)
 (r87:wwj x20)
 (r88:zmD x20)
 (r89:zMg x1)
 (r90:zM8 x3)
 (r91:(0<=52+(-1)*x17\/0<=-53+x17))
 (r92:qeH x3)
 (r93:(0<=60+(-1)*x18\/0<=-61+x18))
 (r94:zL7 x3)
 (r95:(0<=68+(-1)*x23\/0<=-69+x23))
 (r96:xuV x7)
 (r97:qwK x1)
 (r98:zNj x3)
 (r99:zNj x16)
 (r100:zoZ x8)
 (r101:xau x10)
 (r102:qCy x3)
 (r103:qro x19)
 (r104:xIu x10)
 (r105:zRl x3)
 (r106:FUG x24)
 (r107:xuV x10)
 (r108:qro x3)
 (r109:(0<=116+(-1)*x17\/0<=-117+x17))
 (r110:(0<=-30+(-1)*x2\/0<=29+x2))
 (r111:qSY x1)
 (r112:VAu x7)
 (r113:FlC x10)
 (r114:qT1 x3)
 (r115:(0<=132+(-1)*x18\/0<=-133+x18))
 (r116:xUz x14)
 (r117:xau x1)
 (r118:xbo x3)
 (r119:(0<=140+(-1)*x23\/0<=-141+x23))
 (r120:xAH x16)
 (r121:xIu x1)
 (r122:xAH x3)
 (r123:jiH x19)
 (r124:FU1 x10)
 (r125:VVJ x7)
 (r126:xuV x1)
 (r127:jXk x3)
 (r128:xip x24)
 (r129:jpE x10)
 (r130:Fba x3)
 (r131:VNt x15)
 (r132:(0<=-43+(-1)*x6+x24\/0<=42+x6+(-1)*x24))
 (r133:(0<=-64+x1+x4+x9+(-1)*x10+x15\/0<=63+(-1)*x1+(-1)*x4+(-1)*x9+x10+(-1)*x15))
 (r134:FlC x1)
 (r135:jtG x3)
 (r136:(0<=88+(-1)*x15\/0<=-89+x15))
 (r137:(0<=-45+(-1)*x6+x24\/0<=44+x6+(-1)*x24))
 (r138:(0<=x1+x6+x8+2*x9+x10+(-1)*x11+(-1)*x22\/0<=-1+(-1)*x1+(-1)*x6+(-1)*x8+(-2)*x9+(-1)*x10+x11+x22))
 : False := by
 exact Gap74.uci (jYK x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26)
  (efBP (l jV5q) (l jV5r) (l (q (xN3~wgA))) FeH (l (q (qBC~zlh))) (l (q (VY4~jVE~jVL))) (l (o (q (zXv~zeU)) (q (a (a VO1 (v 5)) jVk)))) (l (q (jVZ~jVE))) (l (q (jVZ~jVg))) (l (o (q (a jVn (v 5))) (q jRA))) (l (o (q (jVi~jVs~jVe)) (q (jVi~jVN~jVH)))) (l (o (q qw3) zs7)) (l (o (q jVN) xw7)) (l (o (q jVN) (q qSG))) (l (o xzl (q jVW))) (l (o xzl zpZ)) (l (q (a (v 4) wfP))) Vwx (l jVj3) xHz wzS (l (q (jVE~jVk~woi~jVv))) zec (l jVom) xp8 zfM (l jV5s) (l jV5t) (l (q (jVR~jVZ))) Vq2 (l (o zgh (q (jVp~jVh)))) zHd (l (q (jVv~jVl))) (l jViE) (l (q (a (v 0) jVx))) (l (q (jVj~jVW))) (l (q (wmT~wj3~jVq~wlU~wrt))) (l (q (a (a (a (a (k 4) whD) jVK) wkw) zef))) (l jV5u) (l jV5v) (l (o (q zs6) (q (v 3)))) (l (o (q jVP) (q jVY))) (l jys) VUB (l jV5w) (l jV5x) (l (q (jVY~wgg))) (l (q jV5y)) zzr (l jVj5) qo0 xvM (l Xna) (l (o (q qTx) (q (v 6)))) (l VVT) (l VNV) (l jVoZ) (l jV5D) (l (o (q (a (a (a (v 2) jVE) (v 9)) jVZ)) (q (a (a (a zPx (v 5)) jVC) jVn)))) (l (o (q (jV7~jVE~jV6~jVZ)) (q (a (a (a jkb (v 5)) wgb) jVn)))) (l VMw) (l jVqj) (l VZn) (l (o (q (wpB~jVD)) (q (a (k 4) jVB)))) (l Xdg) (l (o (q (a (a (a (a (a jUW (v 4)) (v 5)) jVQ) jVF) jVD)) (q (a (a (a (jVe~jVY~jVE) (v 6)) (v 7)) jVB)))) zHa xGA (l jK7) (l (o (q (wtS~jVD)) (q (a (k 5) jVB)))) (l jVwR) (l (o (q (VKp~jV6~jVB~jVJ~jVb)) (q (xaU~jVQ~wgb~jVD~jVG~jVO)))) qtX qTZ (l (o (q VBv) (q FuL))) jVjr (l (o (q (wtS~jVH)) (q (a (k 5) (v 2))))) (l (o jsg (q Fcv))) (l XgO) (l (o (q (wh7~jVF)) (q (a (k 2) (v 7))))) (l (o (q (a (a (a (a (a jUW (v 5)) jVQ) jVA) wgb) jVf)) (q (a (a (a (a (jVe~jVE) (v 6)) (v 8)) jV6) jVp)))) zSG (l Vlj) (l (o (q (zG9~jVP)) (q (a zQP (v 3))))) jVhv qqa zjV (l jV5E) (l (o (q FdI) (q FbY))) (l jVuz) (l (o (q (zzw~jVP)) (q (a zS0 (v 3))))) (l (o (q (a (k 52) jVg)) (q (a (k (-53)) jVT)))) (l jVwb) (l (o (q (a (k 60) jVn)) (q (a (k (-61)) jVZ)))) (l (o (q (a (k 17) jVP)) (q (a qez (v 3))))) (l (o (q (a (k 68) jVR)) (q (a (k (-69)) jVU)))) (l (o (q (zfw~jVF)) (q (a (k 8) (v 7))))) (l (o (q (wpB~jVe)) (q (a (k 4) (v 1))))) (l (o (q (a (k 21) jVP)) (q (a qUc (v 3))))) jVhL (l (o (q (zFN~jVA)) (q (a zHA (v 8))))) (l (o (q (zeH~jVD)) (q (a (k 6) jVB)))) (l (o (q (a (k 23) jVP)) (q (a qk9 (v 3))))) (l (o (q (a (k 25) jVi)) (q (qyU~jVh)))) (l (o (q (wrF~jVD)) (q (a (k 7) jVB)))) (l (o (q (zF8~jVP)) (q (a qej (v 3))))) (l (o (q (a (k 27) jVp)) (q (xQT~jVf)))) (l (o (q (zfw~jVD)) (q (a (k 8) jVB)))) (l (o (q (a (k 25) jVP)) (q (a qyU (v 3))))) (l (o (q (a (k 116) jVg)) (q (a (k (-117)) jVT)))) (l (o (q (qKc~jVH)) (q (a (k 29) (v 2))))) (l jVuL) (l (o (q (zBg~jVF)) (q (a zpe (v 7))))) (l jVqt) (l (o (q (a (k 29) jVP)) (q (a qKc (v 3))))) (l (o (q (a (k 132) jVn)) (q (a (k (-133)) jVZ)))) (l (o (q (a (k 33) jVq)) (q (jAR~jVK)))) (l (o (q (zeH~jVe)) (q (a (k 6) (v 1))))) (l (o (q (a (k 32) jVP)) (q (a qz1 (v 3))))) (l (o (q (a (k 140) jVR)) (q (a (k (-141)) jVU)))) (l (o (q (a (k 35) jVr)) (q (xrK~jVc)))) (l (o (q (wrF~jVe)) (q (a (k 7) (v 1))))) (l (o (q (a (k 35) jVP)) (q (a xrK (v 3))))) (l (o (q (a (k 37) jVi)) (q (xFX~jVh)))) (l (o (q (zAX~jVD)) (q (zCe~jVB)))) (l (o (q (zQa~jVF)) (q (a zC5 (v 7))))) (l (o (q (zfw~jVe)) (q (a (k 8) (v 1))))) (l (o (q (a (k 39) jVP)) (q (a (k (-40)) (v 3))))) (l (o (q (a (k 41) jVp)) (q (qVw~jVf)))) (l Vjv) (l (o (q (a (k 40) jVP)) (q (a jA7 (v 3))))) (l (o (q (a (k 84) jVo)) (q (a (k (-85)) jVM)))) (l (o (q (jjH~jVQ~jVf)) (q (a (a (k 42) (v 6)) jVp)))) (l (o (q (a (a (a (a (a jqB (v 1)) (v 4)) (v 9)) jVD) jVM)) (q (a (a (a (a (a (k 63) jVe) jVY) jVC) jVB) jVo)))) (l (o (q (zr0~jVe)) (q (a (k 9) (v 1))))) (l (o (q (a (k 43) jVP)) (q (a jcB (v 3))))) (l (o (q (a (k 88) jVo)) (q (a (k (-89)) jVM)))) (l (o (q (a (a (k (-45)) jVQ) jVf)) (q (a (a (k 44) (v 6)) jVp)))) (l (o (q (a (a (a (a (a VKp (v 8)) jV6) jVB) jVJ) jVb)) (q (xaU~jVQ~jVA~wgb~jVD~jVG~jVO)))))
  (d 48 (uD 0x171032) (d 30 (d 49 (uAA 0x40803026332121) (d 50 (d 51 (uKB 0x4044a8aa660ce733) (d 52 (d 11 (wiP 0x30143a0ca0844346a2825c0850504544593102738982e238684829a8d904122089a5a71a10a09ca8213260d87e6e381421502009908989cd480120dc408a820164458b955e40140bce50452a089a5a71a10a09ca8213260d87e74193b0a9e0f4508a40802642262735200483710252080591162e557900502f3e1f8a11881004c844c4e6a400906e204c4100b222c5caaf200a05e802847c0132113151981c07a0844360498a81095268e1a2408e2a04e8c1c09e09e541134b4e34904e54174c1807e38a541134b4e34904e54174c1807e182441134b4e34904e54174c1807c34120a0233) (wiP 0x74193b0a849088a8606220386e2842a040132113148d08880a90030479c1e1f4e1e2c756a78cf8202c010268381e17cf07a808a408026422629134611101520070873e1fa02310200990898a44d18444054801c21d008a848e408026422629134611101520070874623a0a4f0081050d05009aadc8161fd04f4e4d4c4b4a43c4a6e410e01ed8723079160602e01845468362f868a031d28b16141961216889c447a0c89e62ffef386b923a659a40be660801260f0ee435dd3c84e63fb482eaa100a606134220f0be504e06632320824021189400b8de3a844543220386e2842e093211313b1a8b00241b9c0408b84b222c5d9a15ec0140bcf07a1025612c88b1766857b00502f3e1f8409984b222c5d9a15ec0140bd008a1127612c88b1766857b00502f4623a0a4b0481050d05009a9d8f45801a19d04f4e4d4c4b4a43c4a6e411c03db0e3f17276018454502c2f940a9ca73bd23c338c4dbb7c10228341c17c350cf82812a22291123204e229260d0ae430350a220468cba6408e12b460c09e3a59)) (wiP 0x3a0c9d85424929207))) (wiP 0x1d064ec2a164222a1910520e78f304540550a3e3e0f9d82a53a0fc302904482cda770244fa687894a5420c04486042409b5a29e0a92e9a3a184108868a47ef0720a4c34148400d2de061341e0e8be9a0a021d))) (d 58 (d 59 (d 49 (d 72 (wiP 0x1409030bb698f987e5f8c0013d04f8108d4941e31cfb678f987e5f8c0013ccf0211ee41c2fd5a99f61f2f98009cce02c90c90c1442a382217ca456d63ca2a0dc1c99c090139cd952a0e96f5bae1f1aa82e9892cfb164b20c15e09) (d 10 (d 41 (uBb 0x2ae80429104a8440a918e8a) (uR5 0x3df8a2a0dc3937024054fbab)) (d 11 (d 9 (jU 4262540 0xfbd6c3e6700138949b9813) (d 6 (jU 4266509 0x78cf67c00134db0c020b3) (jU 3152527 0x77f436d9d800468199860208b))) (d 9 (uB6 0x130d2046ad026489d019) (d 67 (d 6 (uY5 0x7cb7cc3f27ce30004f38c8f1810b0f) (uKp 0x1a272ef8cf279270c0013124168e48c02093)) (d 6 (d 68 (d 15 zow zJH) (d 14 (jU 4266636 0x3c687c00134cf3c020b3) (d 73 (d 74 (d 75 (d 41 (uFz 0x1f07e7e789f34c300043e1e7f80411e71) (uJT 0x38bd3d3ad01e6418ca61e21193e5dcde2527b)) (d 41 (uL 0x30e9) (d 76 (d 77 (d 78 (d 79 (d 80 (d 15 zow (d 81 (d 82 (uYO 0x70e9d3de9e1103c1cac380065477370213b) (d 52 (d 83 (uSG 0x1e5e79ff9e2c440f818ca61e21193e5dcde2527b) (d 84 (uBm 0xb376ffdebe519342b4f3000eb478fc0858f) (d 85 (d 86 (d 87 (d 88 (d 89 (d 90 (uNj 0x717a73bf9e2c440f818ca61e21193e5dcde2527b) (d 91 (jU 5343893 0x8eadf7df1f8ce0d8b92c617859cb9081f1ec3f0eb913) (d 56 (d 92 (uF5 0x7ebe37f3e8d39cb0dc9b3d331c6e6184dbac333cfb732c9b8f) (d 93 (jU 5311123 0x20f1f7ef9efb0f0f172730f839cba21b9935d5) (d 61 (d 94 (uF5 0xf93be36b3edd39cb0dc9b3d331c6e6184dbac333cfb732c9b8f) (d 95 (jU 5311122 0x20f2f6afb2fb0f0f172730f839cba1f9935d5) (d 63 (d 96 (d 97 (d 98 (uF5 0xf97d1b633efd39cb0dc9b3d331c6e6184dbac333cfb732c9b8f) (d 99 (jU 5311125 0x171e9ec5f75f61e1e2e4e61f073974437326ba0b0d) (d 69 (d 100 (uOD 0x6f5c3f476977eb985ed86e4ec187d9ce371830dd8b2e3edc64c9b8f) (d 101 (d 102 (jU 6396695 0x3e0fbbe476a3a71c58378c79318e1b8c191b960c678fdb8c589bb) (d 103 (jU 3181327 0xa8e649ee1030580380e291029) (d 104 (wiP 0x1a4d46b30b61b4dcc079de33c5fc36d30ff30b30411b0c0785f6f45174b4b26f7bc638fe009a6238416608236160e8bee0f87dbe976a3ae38b09e3463b89c4088b960c6f1fce21425d700519b170e45f7130b91cce87530bb1dcf07945174b4b263c0102954223906082cef47b3e228ba5a598dde31c4389a611c20b30411b8a06c5f7d178fbd0fc56fbbb1cb0b89b0cf3cce2e20870bf1cf5c26b8920bae028c98d07a2fbf185fd008145174b4b3a55a0229f048342080359128745a380e55e147abab27e2784c4e4e0254e8608126160f8bf0c2d2a8ff5b680cafc3a2112200db44a1d168e039572d2ae956808a7968b1e2dfa227a6c3c86e60e019e4c0038941442c3c2817c8716fa24f5a1d0d907019c98018941022c3c2417cf8bf0fd1da8e9c7160de31e4c6386e30646e58319e3f6e31626ec1866c5c3c17cb563cfd113d361e43730700cf26001c4a0a2161e130bf0e7d127ad0e86c8380ce4c00c4a081161e110be3e1fafcbb51a73961b89b3d331c6e61826dd6199e3edccb26e1e1a25e294f1e4fb8120b801e31380a60ca8e3e5f4fc7b51a73961b89b3d331c6e61826dd6199e3edccb26e1e1a25e5445d893dc2060b00701c522052061161e110bef97c7cfb1b51a73961b89b3d331c6e61826dd6199e3edccb26e1e1aa5e4006d1244110c06a7f07897d8e9efb0f078b89cc1f039cba0fcc4d72a0a21624170be7c5f67d8ed474e38b06f18f2631c371832372c18cf1fb718b13760c3362e1e0bf001b7069044140607a6e41e7d8e9efb0f078b89cc1f039cba20dcc4d72a0a21626170be3e1f6fadb51a73961b89b3d331c6e61826dd6199e3edccb26e1e1a25e41e7d2e9efb0f078b89cc1f039cba20dcc4d74260a21628178bef87c9ef91b51a73961b89b3d331c6e61826dd6199e3edccb26e1e1aa5ea8e7c9ee1030580380e26052061161c0f8be7c1fd7c8ed474e38b06f18f2631c371832372c18cf1fb718b13760c3362e1e0be5b) (d 45 (uNn 0x18bbd1a3efffa7b8fe539003174257627810b0f) (d 111 zBj (uDM 0xfc78d9e7f3be314734f5000cf6c34c020b3)))))) (d 45 (uK 0xb38041554452) (d 111 zBj (uCS 0x3d3cf07db9fcf783ca39a7a6000199f31c34c020b3))))) (d 45 (uAZ 0x419d438f404080252647448e43) (d 111 zBj (uCS 0x7afeaf3cfcfa7bc1e51cd3d30000ccf98e1a601047b)))))) (d 138 (d 45 (uMC 0xafafcdeff860f0aad909a3d1c20b3) zuT) zx2)) (uSY 0xbde5fab7f77ff6396174d8679e6717104397e39eb935c49175c)) (d 138 (d 45 (uYR 0x7afe51af7c7051570a005d2284016e) zuT) zx2)))) (d 138 (d 45 (uYR 0x7b7e31ff777051570a005d2284016e) zuT) zx2)))) (d 45 (uE 0x6380415a52) zBj)))) (d 138 (d 45 (uIG 0x7543418a4e44418d4c92) zuT) zx2)) zzC) zzC) zzC) zzC))) (d 138 (d 45 (s 5 6 6 0x861a76eb2) zuT) zx2))) (d 45 (uHT 0x40602878b43c4029840884483) zqo))) zAn) (uKq 0xe393f53e885d6887b4f8b8822d7137c7b0f5c492e98)) (wiP 0x1441e2d1d1c1c5bf7072198e9000267918520211d844779370040a3c402442220442241832dfa8a7b178cb6d4e82206802492c600028ff34f0085c02675cd114712d2c8fc77cf5d4ee4c991dd5830000ba78edd980408d8200d8a05e2fa90e01e2d0f6783e9cf3fbc1e51cd3d30000ccf98e1a601059852c3d0c020aaa229018bfa8c51c4b4b2fff7ae5f723b9326477560c0002e9e3b7660102360803628180be478b3e22042422134582010228924347009128613b9e1b)) (wiP 0x9ebd7dedebcc4ef4c35d6e4e410f5c4ef1fc3e7228ba5c0b1df5036a883c5a6940a00818e43c4029840884483065bf5152451c4b4b3430082aa88a4062fe70edd3ebc2207839587000ca8ee6e04276111fe11)) (uKf 0x51679f8080a64014a42b8fc73557)))) (wiP 0x9a29281b5445a0f34a8babca114114712d2c8ff9cf9b8f4b5ee723d1f657c9cc002be6e367d5e1f810b07830898b0702fbc941e4b45a8fb11244058fc83b8420abdeea5a0f283aeb8ec6fc2e3d97b0c0004cbb36020b9641864a442917d44d2aaa2ea21)) (wiP 0x1446650451c5f4b41e69512bc042d523202df70f45175f54628e2fa13)))) (uGj 0xfbf8c3f2fc60009e92b3f812413))))))) (wiP 0x59101443048386628033e963e63f47d97c60017089f020bc01d97cfa78f987e8fb17c60023e040be01b2fc188e69a3c9d3530921b8920176c6db46c617db32c91a00a65735a393a567ae50b53167e93452a71eb2524c00964f9106148e357cd36602d180f1b4b3c6995d3c4fb165a6102791d78e38543209a8251de0492ac1807e4418aa0508d090c38701122860a92e9ee687b515ce0214a006135180c8be1c33141ef19cb478a72cb93ebc23010228381d17d1d0510b4404082814482804b4156cf40b21047f968eafe7924164f19e50468a39e0ac60fc6e52484743621081221322a083226063832380456309a2f5e38e150c826a2bde056b05627aa0508d021c387012c304e171d43070a47a790a43941dc1cc26ee6fa60c43f0218293d3c83090e6ee0e6137718be9832f3c0c68e87a2430860a04818aa0508d090c28901122860a92e9ee687b515520214a006135180c8bf540a11a04385120258609c2e52a7e418483f78e6137547d305a0f811d850c050240c1a823b268919a08124a30520719828d62648d9020244912005c476a08ec9a08e68205630489f291aa548a48b4e34214139504264c1807c34120b02024d)) qgw) zO2)))
  ⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,r24⟩⟩⟩,⟨⟨⟨r25,r26⟩,⟨r27,r28⟩⟩,⟨⟨r29,r30⟩,⟨r31,⟨r32,r33⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r34,r35⟩,⟨r36,r37⟩⟩,⟨⟨r38,r39⟩,⟨r40,r41⟩⟩⟩,⟨⟨⟨r42,r43⟩,⟨r44,r45⟩⟩,⟨⟨r46,r47⟩,⟨r48,⟨r49,r50⟩⟩⟩⟩⟩,⟨⟨⟨⟨r51,r52⟩,⟨r53,r54⟩⟩,⟨⟨r55,r56⟩,⟨r57,⟨r58,r59⟩⟩⟩⟩,⟨⟨⟨r60,r61⟩,⟨r62,r63⟩⟩,⟨⟨r64,r65⟩,⟨r66,⟨r67,r68⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r69,r70⟩,⟨r71,r72⟩⟩,⟨⟨r73,r74⟩,⟨r75,r76⟩⟩⟩,⟨⟨⟨r77,r78⟩,⟨r79,r80⟩⟩,⟨⟨r81,r82⟩,⟨r83,⟨r84,r85⟩⟩⟩⟩⟩,⟨⟨⟨⟨r86,r87⟩,⟨r88,r89⟩⟩,⟨⟨r90,r91⟩,⟨r92,⟨r93,r94⟩⟩⟩⟩,⟨⟨⟨r95,r96⟩,⟨r97,r98⟩⟩,⟨⟨r99,r100⟩,⟨r101,⟨r102,r103⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r104,r105⟩,⟨r106,r107⟩⟩,⟨⟨r108,r109⟩,⟨r110,r111⟩⟩⟩,⟨⟨⟨r112,r113⟩,⟨r114,r115⟩⟩,⟨⟨r116,r117⟩,⟨r118,⟨r119,r120⟩⟩⟩⟩⟩,⟨⟨⟨⟨r121,r122⟩,⟨r123,r124⟩⟩,⟨⟨r125,r126⟩,⟨r127,⟨r128,r129⟩⟩⟩⟩,⟨⟨⟨r130,r131⟩,⟨r132,r133⟩⟩,⟨⟨r134,r135⟩,⟨r136,⟨r137,r138⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCnP {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20:ℤ}
 (r0:wdV x12 x5)
 (r1:wzr x13 x12)
 (r2:ze5 x13 x12 x4 x9)
 (r3:wyq x13 x12 x4 x9)
 (r4:zkP x14 x4)
 (r5:wye x14 x4 x13)
 (r6:woR x15 x20 x0 x8 x1)
 (r7:web x4 x6)
 (r8:0<=x4)
 (r9:0<=1+x9)
 (r10:wik x4 x9 x16 x19)
 (r11:0<=x12)
 (r12:wwq x5 x10)
 (r13:wgY x19)
 (r14:0<=x20)
 (r15:wdf x17 x14)
 (r16:wiF x17 x1)
 (r17:wkO x18 x15)
 (r18:0<=x7)
 (r19:wnn x2 x10 x4 x0)
 (r20:wqo x2 x10 x4 x0)
 (r21:wlJ x3 x16 x7 x11 x4 x0)
 (r22:wh8 x2 x3)
 (r23:wdf x7 x8)
 (r24:zjT x11 x18 x16)
 (r25:0<=-5+(-1)*x10+x18+x4+(-4)*x6)
 (r26:bZV x6)
 : False := by
 exact Gap74.uci (jYG x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20)
  (efb (l (q (jVN~wlU))) (l (q (wh7~jVL~zNn))) (l (q (a (qTA~wgT~jVY) (v 9)))) (l (o (q (VQZ~zyX)) (q (a (a (a (a (k 2) jVk) wgF) (v 4)) jVC)))) (l (q (wh7~jVK~jVY))) (l (o (q (a (a (k 3) jVq) (v 4))) (q (jVq~jVL)))) (l (o (q (jVo~jVl~jVj)) (q (jVo~jVA~jVe)))) (l (q (qUL~wkI))) (l jsh) (l (q qfE)) (l (q (jVY~jVC~wiR~jVh))) zIe (l (q (a (a (k 2) wkw) jVB))) Xfy ww3 VLY (l (q (qBC~wrt))) (l (o ziC jVnU)) xuK (l (q (jV7~jVD~wkl~zuF))) (l (q (jV8~jVB~wi6~zkY))) (l (q (wj3~jVr~wiD~jVG~wkl~zuF))) (l (o (q jVH) (q jVP))) (l (q (a jVF (v 8)))) (l (q (jVJ~wkZ~jVr))) (l (q (a (a (wpB~jVD~jVZ) (v 4)) qkm))) (l (o (q qTx) (q (v 6)))))
  (d 17 (s 3 5 7 0x3d88522c8) (d 6 (d 22 (s 3 7 11 0x88909448542a21012a8) (d 26 (uD 0x145027) (jU 3180944 0x481c163ab8480353dc))) (d 26 (uD 0x145027) (d 5 (s 3 6 13 0x3086482020a823a20320) (d 3 (jU 4262285 0x7b1e9cc00ba730185c) (s 3 6 15 0x3086482020a8112688092a0))))))
  ⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨⟨r16,r17⟩,⟨r18,r19⟩⟩⟩,⟨⟨r20,⟨r21,r22⟩⟩,⟨⟨r23,r24⟩,⟨r25,r26⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCnQ {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:ℤ}
 (r0:wdV x8 x3)
 (r1:wzr x9 x8)
 (r2:wyq x9 x8 x2 x6)
 (r3:wdH x10 x9)
 (r4:wye x10 x2 x9)
 (r5:zbz x11 x13 x15 x0 x1)
 (r6:wpJ x5 x12)
 (r7:xJ0 x5 x12)
 (r8:web x2 x4)
 (r9:0<=x2)
 (r10:0<=1+x6)
 (r11:0<=x8)
 (r12:wwq x3 x7)
 (r13:0<=x15)
 (r14:wdf x13 x10)
 (r15:wiF x13 x1)
 (r16:zf2 x14 x11)
 (r17:wdH x0 x12)
 (r18:0<=-5+(-1)*x7+x14+x2+(-4)*x4)
 (r19:bZV x4)
 : False := by
 exact Gap74.uci (jYr x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15)
  (efU (l (q (jVA~wj3))) (l (q (a (a wh7 (v 9)) qQh))) (l (o (q (a (a (k 3) jVC) jIB)) (q (a (a (a (a (k 2) jVC) wf8) (v 2)) jVQ)))) (l (q (jVB~jVC))) (l (o (q (a Vss (v 2))) (q (a jVD (v 9))))) (l (o (q (jVJ~jVL~zxj)) (q (jVJ~jVj~zef)))) (l (o (q jVE) xzl)) (l (o (q zEw) (q jVI))) (l (q (jRH~wkl))) wzE (l (q (a (k 1) (v 6)))) woe (l (q (a (a (k 2) whD) (v 7)))) zgf (l (q (jVk~jVB))) (l (q (qTH~wrt))) (l (o zUs (q (zZp~jVG)))) (l (q (a (v 0) jVN))) (l (q (a (a (wpB~jVF~jVK) (v 2)) wur))) xLO)
  (d 16 (s 3 5 7 0x25684a2e8) (d 5 (d 2 (d 4 zUe (s 2 6 11 0x11144412422105150)) (d 4 zUe (uOp 0x11144410204322105150))) (d 19 (uAE 0x29418) (d 2 (d 4 (d 7 (d 6 zwn zDz) zAj) (d 7 (d 6 zwn (uOp 0x20404104153444105150)) (uOp 0x20404104153405105150))) (d 7 (d 6 zwn (d 4 zDz (s 1 4 15 0xc82223843b22338))) (d 4 zAj (s 1 4 15 0xc82223843a32338)))))))
  ⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,r16⟩,⟨r17,⟨r18,r19⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBcg {zF zH zR zT zX zY za zb zd ze zg zg1 zh zi zk zl zm zo zpi zs zth zy zzd:ℤ} (st:uev ze zi zb zH)
 (r4:(((zm>0)/\(((za+ze)-zi)<zm))->(((((za+ze)-zi)-zm)%2)=0)))
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:zmo za zh zo zy)
 (r8:wsP zth zo zg)
 (r9:(zm>=0))
 (r11:zor zm zi zk)
 (r12:zvc zl zm zth zi)
 (r14:(zy<=1))
 (r17:(zzd>=0))
 (r18:zmx zo zd zF)
 (r23:zlZ zpi za zi zm ze zh)
 (r24:wlq zpi zT)
 (r25:((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\((4*zs)<=(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))))
 (r28:(zg>=0))
 (r30:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))
 (r44:zA8 zX zk zH za zR)
 (r45:zBK zY zo zg zl za zR)
 (r48:zr4 zX zY)
 (r55:(zg=zg1))
 (r57:(zl<=((2*zs)-zo)))
 (r59:((zs>0)->(zl=((2*zs)-zo))))
 (r68:((zY%2)=0))
 :0<=(((((0+(1*zk))+((-1)*zs))+(1*za))+((-2)*(za%2)))+(4*zi)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let zdq0:ℤ:=((za+0-0-zm)/2)
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let zmx4:ℤ:=(max (za+3*0) (zmx3))
  let zmx5:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zdq9:ℤ:=((zY)/2)
  let zdq10:ℤ:=((za)/2)
  exact uCnM (x0:=zR) (x1:=zT) (x2:=zX) (x3:=zY) (x4:=za) (x5:=zdq0) (x6:=zdq1) (x7:=zdq10) (x8:=zdq9) (x9:=zg) (x10:=zg1) (x11:=zh) (x12:=zk) (x13:=zl) (x14:=zm) (x15:=zmx2) (x16:=zmx3) (x17:=zmx4) (x18:=zmx5) (x19:=zo) (x20:=zpi) (x21:=zs) (x22:=zth) (x23:=zy) (x24:=zzd)
   xH9
   om5
   wri
   wlh
   zas
   zaL
   zaD
   woX
   om2
   om0
   (xAV r4)
   r5
   (wnt r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (woA r11)
   (ws1 r12)
   (om3 r14)
   r17
   (wz1 r23)
   (wjo r24)
   (woW r25)
   r28
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wvG r48)
   (wsB r48)
   (wjI r55)
   (zk6 r57)
   (ww9 r68)
   (by clear*-no;omega)
   om6
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq0:ℤ:=((za+1-0-zm)/2)
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx4:ℤ:=(max (za+3*0) (zmx3))
  let zmx5:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx8:ℤ:=(if 0<zg1 then 1 else 0)
  let zdq9:ℤ:=((zY)/2)
  let zdq10:ℤ:=((za)/2)
  exact uCnN (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zX) (x4:=zY) (x5:=za) (x6:=zd) (x7:=zdq0) (x8:=zdq1) (x9:=zdq10) (x10:=zdq9) (x11:=zg) (x12:=zg1) (x13:=zh) (x14:=zk) (x15:=zl) (x16:=zm) (x17:=zmx2) (x18:=zmx3) (x19:=zmx4) (x20:=zmx5) (x21:=zmx8) (x22:=zo) (x23:=zpi) (x24:=zs) (x25:=zth) (x26:=zy) (x27:=zzd)
   qcq
   qRG
   om5
   wqp
   wri
   wlh
   zha
   zki
   zdr
   wrT
   wqV
   zde
   woX
   qhw
   wqM
   om2
   om0
   r5
   (wnt r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (woA r11)
   (ws1 r12)
   (om3 r14)
   r17
   (om9 r18)
   (wku r18)
   (zd7 r23)
   (wjo r24)
   (woW r25)
   r28
   (zdl r30)
   (wrj r30)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wvG r48)
   (wsB r48)
   (wjl r55)
   (wjI r55)
   (zk6 r57)
   (zgB r59)
   (ww9 r68)
   (by clear*-no;omega)
   (by clear * -;omega)
   om6
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq0:ℤ:=((za+1-0-zm)/2)
  let zdq1:ℤ:=((1+zm)/2)
  let zmx3:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx4:ℤ:=(max (za+3*0) (zmx3))
  let zmx5:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx7:ℤ:=(if 0<zg then 1 else 0)
  let zmx8:ℤ:=(if 0<zg1 then 1 else 0)
  let zdq9:ℤ:=((zY)/2)
  let zdq10:ℤ:=((za)/2)
  exact uCnO (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zX) (x4:=zY) (x5:=za) (x6:=zd) (x7:=zdq0) (x8:=zdq1) (x9:=zdq10) (x10:=zdq9) (x11:=zg) (x12:=zg1) (x13:=zh) (x14:=zk) (x15:=zl) (x16:=zm) (x17:=zmx3) (x18:=zmx4) (x19:=zmx5) (x20:=zmx7) (x21:=zmx8) (x22:=zo) (x23:=zpi) (x24:=zs) (x25:=zy) (x26:=zzd)
   qcq
   qRG
   wn2
   om5
   zha
   zki
   zdr
   wrT
   wqV
   zde
   woX
   wqM
   wrx
   (by clear * -;omega)
   qhw
   wqM
   om2
   om0
   om0
   r5
   (wnt r6)
   (om7 r7)
   r9
   (woA r11)
   (om3 r14)
   r17
   (om9 r18)
   (wku r18)
   (zd7 r23)
   (wjo r24)
   (woW r25)
   r28
   (wuc r30)
   (wrY r30)
   (zdl r30)
   (wrj r30)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wvG r48)
   (wsB r48)
   (wjl r55)
   (wjI r55)
   (zk6 r57)
   (zgB r59)
   (ww9 r68)
   (by clear*-no;omega)
   om6
   (by clear * -;omega)
   wjV
   wjV
   jDz
   om8
   (by clear * -;omega)
   wuk
   jt3
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   wyV
   jkW
   zkF
   (by clear * -;omega)
   zIW
   (by clear * -;omega)
   om8
   wjV
   wjV
   (by clear * -;omega)
   zJh
   (by clear * -;omega)
   wui
   (by clear * -;omega)
   zNY
   zkM
   xfU
   zl3
   zN5
   (by clear * -;omega)
   (by clear * -;omega)
   om6
   zNz
   qub
   qc5
   zl3
   wjV
   (by clear * -;omega)
   (by clear * -;omega)
   qQ6
   qWC
   (by clear * -;omega)
   qRi
   (by clear * -;omega)
   xn8
   (by clear * -;omega)
   (by clear * -;omega)
   xIg
   xaV
   xaV
   jaw
   (by clear * -;omega)
   xYZ
   (by clear * -;omega)
   (by clear * -;omega)
   qlG
   (by clear * -;omega)
   (by clear * -;omega)
   qZy
   (by clear * -;omega)
   (by clear * -;omega)
   xfU
   (by clear * -;omega)
   (by clear * -;omega)
   jgK
   (by clear * -;omega)
   xu8
   qK6
   xiE
   (by clear * -;omega)
   xHu
   jBm
   xHu
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   jAF
   (by clear * -;omega)
   xc5
   (by clear * -;omega)
   xIU
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   xn0
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq1:ℤ:=((1+zm)/2)
  let zmx3:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx4:ℤ:=(max (za+3*1) (zmx3))
  let zmx5:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zdq10:ℤ:=((za)/2)
  exact uCnP (x0:=zR) (x1:=zT) (x2:=zX) (x3:=zY) (x4:=za) (x5:=zdq1) (x6:=zdq10) (x7:=zg) (x8:=zg1) (x9:=zh) (x10:=zk) (x11:=zl) (x12:=zm) (x13:=zmx3) (x14:=zmx4) (x15:=zmx5) (x16:=zo) (x17:=zpi) (x18:=zs) (x19:=zy) (x20:=zzd)
   om5
   zbn
   zfj
   wyF
   zlV
   wyR
   woX
   om0
   r5
   (wtJ r6)
   (om7 r7)
   r9
   (wxN r11)
   (om3 r14)
   r17
   (wzG r23)
   (wjo r24)
   (woW r25)
   r28
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wsB r48)
   (wjI r55)
   (zk6 r57)
   (by clear*-no;omega)
   om6
 ·let zdq1:ℤ:=((1+zm)/2)
  let zmx3:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx4:ℤ:=(max (za+3*1) (zmx3))
  let zmx6:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zmx8:ℤ:=(if 0<zg1 then 1 else 0)
  let zdq10:ℤ:=((za)/2)
  exact uCnQ (x0:=zF) (x1:=zT) (x2:=za) (x3:=zdq1) (x4:=zdq10) (x5:=zg1) (x6:=zh) (x7:=zk) (x8:=zm) (x9:=zmx3) (x10:=zmx4) (x11:=zmx6) (x12:=zmx8) (x13:=zpi) (x14:=zs) (x15:=zzd)
   om5
   zbn
   wyF
   zj4
   wyR
   zdj
   wrx
   qhw
   om0
   r5
   (wtJ r6)
   r9
   (wxN r11)
   r17
   (wzG r23)
   (wjo r24)
   (zgC r25)
   (zdl r30)
   (by clear*-no;omega)
   om6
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
private abbrev zte:=(uP 0x594e850aa)
private abbrev zVm:=(uDl 0xc65ea96e3e4e8f861214a32f7e18)
private abbrev zTv:=(uE 0xa04741404b)
private abbrev qeZ:=(s 3 7 19 0x591412285025202c51222c5a998080730)
private abbrev zWo:=(uFI 0x8d0559024494912500817)
private abbrev qqI:=(s 3 8 23 0xc3e1822241112221444b4a1229251830206080a04a4b90)
private abbrev qlw:=(jU 4264341 0x5bd3d4e71ae80f1292b74c11798107ac)
private abbrev qpz:=(s 3 6 19 0x229914212524902cd2c845740e210)
private abbrev qpB:=(s 4 7 7 0x12529a2255610)
private abbrev qxa:=(uAA 0x864d4143202052)
private abbrev qBY:=(uIA 0x42cd010808092120511104220a881225b93)
private abbrev qec:=(uY3 0x636dcf23e3d971a2703d70f54ce8489306d86a5c)
private abbrev qhq:=(s 4 8 9 0x89432b211010244923)
private abbrev zZi:=(uPi 0x1db9dd98a3562265455489fa8)
private abbrev zTI:=(jU 5345687 0x75d718bc5ca539885af42f41c140514aece2fb8b8)
private abbrev qto:=(uIA 0x888d0c0404599c4441090308088c231cd20)
private abbrev qq3:=(s 5 9 4 0x8e38c648b)
private abbrev zYL:=(uAB 0x854d51416721212d)
private abbrev qe7:=(uHS 0x1059a6409d22542854a3)
private abbrev qfA:=(uAx 0x438c418141406040443744717620408a70)
private abbrev qsl:=(jU 6294037 0x68cefa5f7ae3d7973a78ca7d5d2e14ab905085638dfaae)
private abbrev qtc:=(uEs 0x3f3cbd4e16ea1f9747c5214a7187bf0f)
private abbrev qdT:=(uR 0x9b514520214041414d)
private abbrev qeJ:=(uAF 0x4890c4c209191840)
private abbrev qmT:=(jU 4236041 0xf8bce96c200129e63)
private abbrev qoR:=(uA0 0x1224210c9241209151243)
private abbrev qCI:=(uB7 0x1494b0548502e)
private abbrev qql:=(uK 0xad4e4141424a)
private abbrev qyb:=(uW 0x8c35442d20202125492220)
private abbrev qe9:=(uDb 0xe092243010192e4101742850cb)
private abbrev qyG:=(uAk 0xc22f35422140292820201711134b)
private abbrev qtl:=(uIU 0x163c5c42541da012014a90b87c3)
private abbrev qL2:=(d 42 (jU 6296083 0x34f5c4d9c4c261db0d5c113244e33939699c105e5db) (d 78 qql (d 3 (uGA 0xd6fe8d384663846209d0cd1d8046600c444d646394e93a33) (uEt 0x11bf0f059b8588b44d7605981145546e72c93))))
private abbrev qLD:=(uL5 0x393278d044006e44e263)
private abbrev qtr:=(uYN 0x1e13e4042001ca22784c7)
private abbrev qdN:=(uL6 0x137e48b880ae0984118fc8e446)
private theorem xt7 {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) -> False) (r:known c (follow g i true) -> False) (h:known c g):False :=
 (choose h i).elim l r
private def wd2:=tree85 d (fun _=>zte) (rL8 [(uP),(uCb),((fun t=>jU (t%268435456) (t >>> 28))),(uAI),(s 3 7 18),(s 4 6 7),(s 3 6 21),(s 3 8 23),(s 3 10 18),(s 4 7 8),(s 3 9 18),(s 3 8 18),(uKB),(s 4 6 9),(uNk),(uZY),(s 3 6 20),(s 3 7 19),(uJ8),(uP4),(uFx)] (uP)).get (uP) 6 1 5
theorem uCnR {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ℤ}
 (r0:wdV x17 x9)
 (r1:wpb x18 x17 x23)
 (r2:wk6 x18 x17 x23)
 (r3:wjT x19 x17)
 (r4:wvy x19 x17 x7 x14)
 (r5:zFz x19 x17 x7 x14)
 (r6:wdH x20 x19)
 (r7:wqK x20 x7 x19)
 (r8:wwQ x1 x2 x10)
 (r9:we7 x3 x11)
 (r10:we7 x7 x12)
 (r11:web x7 x12)
 (r12:0<=x14)
 (r13:wnY x7 x14 x21 x25)
 (r14:wik x7 x14 x21 x25)
 (r15:weQ x23 x21 x13)
 (r16:wed x23 x21 x13)
 (r17:0<=x17)
 (r18:wdV x17 x23)
 (r19:wgw x9 x15)
 (r20:wdf x16 x18)
 (r21:0<=x25)
 (r22:wgY x25)
 (r23:0<=x27)
 (r24:who x21 x8 x0)
 (r25:wiS x21 x8 x0)
 (r26:wdf x22 x20)
 (r27:0<=x13)
 (r28:wiF x22 x1)
 (r29:wnn x4 x15 x7 x1)
 (r30:wqo x4 x15 x7 x1)
 (r31:wlJ x5 x21 x13 x16 x7 x1)
 (r32:wki x3 x21 x13 x2 x7 x1)
 (r33:wk9 x3 x21 x13 x2 x7 x1)
 (r34:wj1 x6 x21 x13 x26 x7 x1)
 (r35:zbh x6 x21 x13 x26 x7 x1)
 (r36:wjW x4 x5)
 (r37:wh8 x4 x5)
 (r38:wdH x25 x0)
 (r39:wdf x25 x0)
 (r40:wdH x26 x27)
 (r41:wgw x10 x24)
 (r42:wdV x3 x11)
 (r43:XjU x6 x4)
 (r44:0<=-1+(-1)*x15+x8+(-2)*x21+(-1)*x7+2*x12+(-1)*x26+2*x2+(-2)*x24)
 (r45:bZV x1)
 (r46:(0<=-1+(-1)*x7+x12+(-2)*x1\/0<=x7+(-1)*x12+2*x1))
 (r47:(0<=-1+(-1)*x19+x17+(-3)*x1\/0<=x19+(-1)*x17+3*x1))
 (r48:zhZ x12 x21)
 (r49:(0<=(-1)*x14+x8+x0+x1\/0<=-1+x14+(-1)*x8+(-1)*x0+(-1)*x1))
 (r50:wj2 x12)
 (r51:zeo x9 x13)
 (r52:(0<=-1+(-1)*x1+x2+(-1)*x10+x13+x21+(-1)*x7+(-1)*x11\/0<=x1+(-1)*x2+x10+(-1)*x13+(-1)*x21+x7+x11))
 : False := by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
  (ef1 jOQ (l (q (jVZ~wjq~jVU))) (l jVhx) (l jVhy) (l jVhz) (l (o jVh0 (q jVh1))) FOr (l jZc) VGf XkZ Fmm jq7 zdm (l (q jVh2)) jO7 jUF (l jVrG) wwZ (l (q (jVg~wmX))) jPE FeN wvA xp8 zfE Fdy (l (q (a (jVx~wf8) (v 0)))) jMc wzS (l (q (zRy~wrt))) jl0 jsM jMD jRn (l jVrH) Fbz (l jVrI) qSV xpZ VQE xuE xvx (l (q (wfP~jVf))) VXv jVh3 (l (q (jVrJ~woK))) xEO (l (o (q (xsd~jVI~wuD)) (q (a (a (v 7) jVN) wph)))) (l (o (q (qdS~jVT~zrc)) (q (jVh~jVg~wng)))) (l XmO) (l (o (q (a (a (a jVq (v 8)) (v 0)) (v 1))) (q (qp4~jVA~jVj~jVe)))) xrZ (l (o (q (jVC~jVL)) (q (zHg~jVk)))) (l jVrK))
  (wd2 0x5ad180b3de0a7205d6308f9a12507e019a73282730820b8402010ba381d911020901c201896a0fa9ca00592e3ff8cf1ec467c9ecf9531a66012578dfbc780a2132c158b998821610101168c8e104245cbe43ddc0404e3ae4815939a3cc28f5f2e8c07e30363e30727c26870316030192210114118301c90219034b4056290a00592e2860450101288811422080ca552a0545441147de9583104ad5b4448469408229a25c6910990a20a92803d0f9f49b85ccc7dc63372cd8746dd59c6cc1b7c9e3a77866c173fe32f52b73e6d3e1848529cbef1c02088c90442f9b479a7bf4f3094fc87be46819e04ab1ae14042ee50822aa2a26f300737a1215094d1438450020ce2879d390ad720801a0a6af97048600c246542217292116b0621d5bc4960961cae1c8a658080dc8115dd690700b2f320562c190a4e189cb81c0e89454e1cd90e665a7899180245fa1695522a20887c91c4671448e558c330c4958a80a15cc24eb509820c4d01c9e203c2914809012353aa848240254e86dc23212306dce016a3e01588238200929502830b82a1488d088a91431943198d10914b005c7e629250210a1a309428a4d931a3125012101b9022bbad20e0165f8212596060673b430cf21b938941bc00f93992617263230287e4273479851f7caaaaa303f18e4f15f82888c88482f7021e4e68f30a3e78cc1f228c12e9e0d63cf0d339d02888cc05c2e8181140404a22042220092080ca552ae00c441287a8a15e8938120e41)
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨r16,⟨r17,r18⟩⟩⟩,⟨⟨r19,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,r25⟩⟩⟩⟩⟩,⟨⟨⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨r30,r31⟩⟩⟩,⟨⟨r32,⟨r33,r34⟩⟩,⟨⟨r35,r36⟩,⟨r37,r38⟩⟩⟩⟩,⟨⟨⟨r39,⟨r40,r41⟩⟩,⟨⟨r42,r43⟩,⟨r44,r45⟩⟩⟩,⟨⟨r46,⟨r47,r48⟩⟩,⟨⟨r49,r50⟩,⟨r51,r52⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCnS {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ℤ}
 (r0:wdV x17 x9)
 (r1:wk6 x18 x17 x23)
 (r2:zfW x19 x17)
 (r3:zbD x19 x17 x7 x14)
 (r4:wdH x20 x19)
 (r5:wqK x20 x7 x19)
 (r6:wwQ x1 x2 x10)
 (r7:we7 x3 x11)
 (r8:we7 x7 x12)
 (r9:0<=x14)
 (r10:wnY x7 x14 x21 x25)
 (r11:wik x7 x14 x21 x25)
 (r12:weQ x23 x21 x13)
 (r13:wed x23 x21 x13)
 (r14:0<=x17)
 (r15:wdV x17 x23)
 (r16:wgw x9 x15)
 (r17:wdf x16 x18)
 (r18:0<=x25)
 (r19:wgY x25)
 (r20:0<=x27)
 (r21:who x21 x8 x0)
 (r22:wdf x22 x20)
 (r23:0<=x13)
 (r24:0<=x22+4*x1)
 (r25:wnn x4 x15 x7 x1)
 (r26:wqo x4 x15 x7 x1)
 (r27:wlJ x5 x21 x13 x16 x7 x1)
 (r28:wki x3 x21 x13 x2 x7 x1)
 (r29:wk9 x3 x21 x13 x2 x7 x1)
 (r30:wj1 x6 x21 x13 x26 x7 x1)
 (r31:zbh x6 x21 x13 x26 x7 x1)
 (r32:wjW x4 x5)
 (r33:wh8 x4 x5)
 (r34:wdf x25 x0)
 (r35:wdH x26 x27)
 (r36:wgw x10 x24)
 (r37:wdV x3 x11)
 (r38:XjU x6 x4)
 (r39:0<=-1+(-1)*x15+x8+(-2)*x21+(-1)*x7+2*x12+(-1)*x26+2*x2+(-2)*x24)
 (r40:zhZ x12 x21)
 (r41:(0<=-1+(-1)*x1+x2+(-1)*x10+x13+x21+(-1)*x7+(-1)*x11\/0<=x1+(-1)*x2+x10+(-1)*x13+(-1)*x21+x7+x11))
 : False := by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
  (b 21 (b 10 (b 5 (b 2 XdX (b 3 (l (q (qFN~zid))) (b 4 (l VIV) FOr))) (b 7 (b 6 (l jZc) VGf) (b 8 XkZ (b 9 Fmm zdm)))) (b 15 (b 12 (b 11 (l (q jVh2)) jO7) (b 13 jUF (b 14 (l jVrG) wwZ))) (b 18 (b 16 (l (q (jVg~wmX))) (b 17 jPE FeN)) (b 19 wvA (b 20 xp8 zfE))))) (b 31 (b 26 (b 23 (b 22 Fdy jMc) (b 24 wzS (b 25 Vc7 jl0))) (b 28 (b 27 jsM jMD) (b 29 jRn (b 30 (l jVrH) Fbz)))) (b 36 (b 33 (b 32 (l jVrI) qSV) (b 34 xpZ (b 35 xuE xvx))) (b 39 (b 37 (l (q (wfP~jVf))) (b 38 VXv jVh3)) (b 40 (l (q (jVrJ~woK))) (b 41 (l XmO) (l jVrK)))))))
  (d 40 (uP 0x544e85028) (d 41 (d 38 (s 4 6 9 0x22411511512756) (d 5 (d 33 (s 3 8 20 0xc141608040205462281110204121696d41e01468) (d 1 (uZY 0xfce8cf8ba883727d8e6cd1468c519bba36e2119314) (jU 6392216 0x279b1a771843729d8edcc8c64c319b3c7636ea51d30c))) (d 33 (d 3 (uOq 0xc141608040206462300908204121715541e0090a70) (jU 5345686 0x1f59e38608a9f4802010ca38c3c165f010b0)) (d 1 (jU 5310870 0x7cf19e3d887c9ecf8d31a66012538df9cc) (d 38 (jU 4262290 0xccc6f3459e7969523118946f98c) (uZY 0xfcf843e3ee30dc9f6181f1b38d98228349e37f3822)))))) (d 5 (d 32 (d 1 (jU 5343513 0xf97555d44657980180804550438a8d1f181c10) (jU 6424858 0x7e5eb55eb14c57cc00310c114b5028e0c05353f1c17028)) (jU 5345685 0x2f1f3a7ce1929781248639f8e4cb2b8c14f0)) (d 32 (d 1 (uYU 0x1e1ca39034740a420404a64f700) (uJW 0xf879a3cc2547a0165184822106727dc10)) (d 3 (jU 6390038 0x3f0f9d1f3864a3f02080c7056295349f410b0) (jU 5308694 0xf879a3cc2547c10811814451c9e8450))))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,⟨r16,r17⟩⟩,⟨r18,⟨r19,r20⟩⟩⟩⟩⟩,⟨⟨⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩,⟨⟨r26,r27⟩,⟨r28,⟨r29,r30⟩⟩⟩⟩,⟨⟨⟨r31,r32⟩,⟨r33,⟨r34,r35⟩⟩⟩,⟨⟨r36,⟨r37,r38⟩⟩,⟨r39,⟨r40,r41⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def whd:=tree85 d (fun i=>[zVm,zTv,qeZ,zWo,qqI,qlw,qpz].getD i zVm) (rL8 [(uAB),(uAI),(uHS),(s 3 5 16),(uDk),(uIA),(s 3 7 18),(uNl),(uEs),((fun t=>jU (t%268435456) (t >>> 28))),(uE),(uCx),(uAm),(uF1),(uAA),(uEf),(uCb),(uNk),(s 3 6 21),(s 3 6 22),(uAC),(uGt),(uJ7),(s 3 8 24),(uB6),(uF2),(uA6),(uCD),(uST)] (uAB)).get (uAB) 6 3 5
theorem uCnT {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28:ℤ}
 (r0:wdV x17 x9)
 (r1:wk6 x18 x17 x24)
 (r2:zfW x19 x17)
 (r3:wvy x19 x17 x7 x14)
 (r4:zbD x19 x17 x7 x14)
 (r5:wdH x20 x7)
 (r6:wdH x20 x19)
 (r7:wqK x20 x7 x19)
 (r8:wpJ x13 x21)
 (r9:wwQ x1 x2 x10)
 (r10:we7 x3 x11)
 (r11:we7 x7 x12)
 (r12:0<=x14)
 (r13:wnY x7 x14 x22 x26)
 (r14:wik x7 x14 x22 x26)
 (r15:weQ x24 x22 x13)
 (r16:wed x24 x22 x13)
 (r17:0<=x17)
 (r18:wdV x17 x24)
 (r19:wgw x9 x15)
 (r20:wdf x16 x18)
 (r21:0<=x26)
 (r22:wgY x26)
 (r23:0<=x28)
 (r24:who x22 x8 x0)
 (r25:wiS x22 x8 x0)
 (r26:wdH x23 x20)
 (r27:wdf x23 x20)
 (r28:wiF x23 x2)
 (r29:0<=x13)
 (r30:wdH x26 x21)
 (r31:0<=x23+4*x1)
 (r32:qbX x4 x15 x7 x1)
 (r33:qvm x4 x15 x7 x1)
 (r34:wlJ x5 x22 x13 x16 x7 x1)
 (r35:wki x3 x22 x13 x2 x7 x1)
 (r36:wk9 x3 x22 x13 x2 x7 x1)
 (r37:wj1 x6 x22 x13 x27 x7 x1)
 (r38:zbh x6 x22 x13 x27 x7 x1)
 (r39:wjW x5 x4)
 (r40:wh8 x4 x5)
 (r41:wfS x6 x3 x5)
 (r42:wdH x26 x0)
 (r43:wdf x26 x0)
 (r44:wdH x27 x28)
 (r45:wgw x10 x25)
 (r46:wdV x3 x11)
 (r47:XjU x6 x4)
 (r48:0<=-1+(-1)*x15+x8+(-2)*x22+(-1)*x7+2*x12+(-1)*x27+2*x2+(-2)*x25)
 (r49:Fj0 x22 x26 x8)
 (r50:(0<=x19+(-1)*x23+(-1)*x1+(-1)*x17\/0<=-1+(-1)*x19+x23+x1+x17))
 (r51:bZV x10)
 (r52:FCl x22 x8 x2 x25)
 (r53:bZa x9)
 (r54:(0<=-1+2*x17+(-1)*x20+x12\/0<=(-2)*x17+x20+(-1)*x12))
 (r55:zhZ x12 x22)
 (r56:(0<=1+(-1)*x23+(-3)*x2+(-3)*x1+(-1)*x4+(-1)*x7\/0<=-2+x23+3*x2+3*x1+x4+x7))
 (r57:bZV x11)
 (r58:FZ0 x1 x10 x11 x13)
 : False := by
 exact Gap74.uci (jYJ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28)
  (ef7 jOQ jVh4 (l (q (qFN~zid))) (l jVhz) (l VIV) (l (q (jVS~jVF))) FOr (l jZc) (l (o xd7 xw7)) VGf XkZ Fmm zdm (l (q jVh5)) (l (q jVh6)) (l jVh7) (l (q (VgY~whA))) wwZ (l (q (jVg~wpd))) jPE FeN zfM xLl zoO (l (q jVh8)) (l jVrL) (l (q (jVU~jVl))) jjU Vq2 wzS (l (q (jVV~jVx))) (l jViA) (l (q (jVrM~wrt))) (l (q (jVrN~zef))) (l (q jViB)) (l jViC) (l jVrO) (l jVrP) (l jVrQ) (l jVrR) xpZ jVhV VYZ Vkc jTp VZw VXv jVh3 (l (q (a (a (a (a (a (a (a qdh (v 8)) wlj) jVF) wgF) jVm) jV7) wzA))) (l (o (q (a (zzp~jVV) (v 8))) (q (jVO~jVs~jVA)))) (l (o (q (jVh~jVR~jVe~jVg)) (q (a (a (qdS~jVU) (v 1)) jVT)))) zSG (l (o (q (jVO~jVA~jVH~jVv)) (q (a (a (a zzp (v 8)) (v 2)) jV9)))) qlC (l (o (q (jV2~wkN~jVl~jVI)) (q (wjq~jVS~jVN)))) (l (o (q VJ7) (q VTV))) (l (o (q (qnb~zxP~zrc~jVY~jVF)) (q (a (a (xMk~zpa~wng) (v 4)) (v 7))))) zh3 (l (o (q (jUW~jVD~jVG~jVk)) (q (jVe~jVB~jVJ~jVL)))))
  (d 4 (whd 0x10c94360ebd7897c65e61569f4604b551845ea91eb01e4704138e5f5a5de3ea763e8e00442596397dfa3808dbf73e71e6379e57b52e547be002d7936e02084ca04a9e5c43cd3ccaad09929c7e542cbc48a00b00f33b1f82c5611bfd6104c97e89e4f3e01403ebf5488808484052bb4f30adf5f4604b751465f3009602088c90449f2448e6c2480507debcc65e61569f463d60209565e63d0a580f238ea0082632f559cf507894846108d3cbc7821230109f8810c124c529f2425caa14860231029c0406e810c12898d9a244500890510c08080589401197e2c83958171417275814f81910971456e01c27d11526086bd2a4354c8ad60a0f884811a160851a14aa900282f2448e6c2480507c2a920a1901023c40200e27) (whd 0x19ba6ea40af3f67563c89aa584e9c501d909abe070102465c274f9c43239f8bde4f0f539c68f787894f2a4c058107e023e73f17bc9e1ea738d1ef0f129e74940b037805111950a53c86475525e79eacac7904884d5c26887e749508f010b39477d79e0cb1fc8e0e45110204d458349ffced70c1367d3a3ea219c59367c2c1f17b5430b0146feed03b862211502280b0832268d29380c0913400e6bf2c83299ec56f4f9c33651d731cb3cde081118c57638f01567eae884c52214101017462c5104690898128450b2012c388eb5214285c9204444a0298f3a941f0c1112088909010a225a50914928c18102040502525c80617f1a558e021089b161c1827622f09240cd48a42c08f1244d40556e618f5ee30a6086739287e4cc223be5d671f7236e414d7cba011342312109011a00294f3883795291888aa512482546da49124d210e287880867cd1888aa5128951b692449348638a1e202097416c85040405d2c01028823428889013047200961c8368524f2f56f4f538c635d01e25256aef0c3cc0dac08a3cf5fbce1e617f5de0048c873a089e8de01044654274fe1ca92504b2282450214a4058a24458b530820201cc0258718084226c5870609d88bc24903352a90a023c4b280a5fe5d0089a10541000e7764f79e2a1d1c02c56c15810700411a8f0813ca47))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨r15,r16⟩⟩,⟨⟨r17,r18⟩,⟨r19,r20⟩⟩⟩,⟨⟨⟨r21,r22⟩,⟨r23,r24⟩⟩,⟨⟨r25,r26⟩,⟨r27,r28⟩⟩⟩⟩⟩,⟨⟨⟨⟨r29,⟨r30,r31⟩⟩,⟨⟨r32,r33⟩,⟨r34,r35⟩⟩⟩,⟨⟨⟨r36,r37⟩,⟨r38,r39⟩⟩,⟨⟨r40,r41⟩,⟨r42,r43⟩⟩⟩⟩,⟨⟨⟨r44,⟨r45,r46⟩⟩,⟨⟨r47,r48⟩,⟨r49,r50⟩⟩⟩,⟨⟨⟨r51,r52⟩,⟨r53,r54⟩⟩,⟨⟨r55,r56⟩,⟨r57,r58⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def wna:=tree85 d (rL8 [qpB,qxa,qBY,qec,qhq,zZi,zTI,qto] qpB).get (rL8 [(s 4 7 8),((fun t=>jU (t%268435456) (t >>> 28))),(s 3 6 15),(uCb),(uU0),(s 3 5 15),(uDc),(s 4 8 10),(uAw),(uCP),(uVk),(s 3 8 19),(s 3 9 19),(s 3 8 18),(uQB),(uBH),(s 3 6 17),(uOK),(s 2 9 26),(uZD)] (s 4 7 8)).get (s 4 7 8) 6 3 5
theorem uCnU {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ℤ}
 (r0:wdV x16 x8)
 (r1:0<=x17)
 (r2:wpb x17 x16 x23)
 (r3:wk6 x17 x16 x23)
 (r4:wzr x18 x16)
 (r5:ze5 x18 x16 x6 x13)
 (r6:wyq x18 x16 x6 x13)
 (r7:zkP x19 x6)
 (r8:wdH x19 x18)
 (r9:wye x19 x6 x18)
 (r10:wqA x12 x20)
 (r11:wwQ x1 x2 x9)
 (r12:we7 x3 x10)
 (r13:we7 x6 x11)
 (r14:web x6 x11)
 (r15:0<=1+x13)
 (r16:wik x6 x13 x21 x25)
 (r17:weQ x23 x21 x12)
 (r18:wed x23 x21 x12)
 (r19:0<=x16)
 (r20:wdV x16 x23)
 (r21:wwq x8 x14)
 (r22:wyB x15 x17)
 (r23:0<=x25)
 (r24:wgY x25)
 (r25:0<=x27)
 (r26:who x21 x7 x0)
 (r27:wiS x21 x7 x0)
 (r28:wdf x22 x19)
 (r29:0<=x12)
 (r30:wdf x25 x20)
 (r31:0<=x22+4*x1)
 (r32:wnn x4 x14 x6 x1)
 (r33:wqo x4 x14 x6 x1)
 (r34:wlJ x5 x21 x12 x15 x6 x1)
 (r35:wki x3 x21 x12 x2 x6 x1)
 (r36:wk9 x3 x21 x12 x2 x6 x1)
 (r37:wjW x4 x5)
 (r38:wh8 x4 x5)
 (r39:wdH x25 x0)
 (r40:wdf x25 x0)
 (r41:wdH x26 x27)
 (r42:wgw x9 x24)
 (r43:wdV x3 x10)
 (r44:0<=-5+(-1)*x14+x7+(-2)*x21+(-1)*x6+2*x11+(-1)*x26+2*x2+(-2)*x24)
 (r45:(0<=-1+(-1)*x17+x16+(-2)*x23+x12+x25+x7\/0<=x17+(-1)*x16+2*x23+(-1)*x12+(-1)*x25+(-1)*x7))
 (r46:(0<=-3+(-1)*x21+(-1)*x17+2*x25+2*x7+(-1)*x4+(-2)*x6+(-4)*x1+(-1)*x5\/0<=2+x21+x17+(-2)*x25+(-2)*x7+x4+2*x6+4*x1+x5))
 (r47:VDa x21 x12 x25 x7)
 (r48:xPW x6 x11 x1)
 (r49:(0<=-3+x16+x6+(-1)*x13+(-1)*x19+(-1)*x1+(-1)*x9+x10+(-1)*x14+(-1)*x21+x7+x4+(-1)*x12\/0<=2+(-1)*x16+(-1)*x6+x13+x19+x1+x9+(-1)*x10+x14+x21+(-1)*x7+(-1)*x4+x12))
 (r50:(0<=-3+3*x1+(-1)*x9+x10+2*x6+(-2)*x21+(-1)*x14+x4+(-1)*x12\/0<=2+(-3)*x1+x9+(-1)*x10+(-2)*x6+2*x21+x14+(-1)*x4+x12))
 (r51:(0<=-3+3*x16+(-1)*x13+(-1)*x14+x4+x1\/0<=2+(-3)*x16+x13+x14+(-1)*x4+(-1)*x1))
 (r52:(0<=-1+(-1)*x21+x25+x16+x7\/0<=x21+(-1)*x25+(-1)*x16+(-1)*x7))
 (r53:zhZ x11 x21)
 : False := by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
  (ef2 FeH wwZ (l (q (VY4~jVU))) (l (o ziE (q (VO1~jVR)))) (l jVrS) (l (q (jPi~wjk~jVQ~jVL))) (l (o xZY (q jVrT))) (l (q (jlh~jVQ))) VQ7 (l jVrU) (l (o xzl zs7)) (l (q (VFB~jVH~jV6))) (l (q (a (v 3) wfP))) jZ1 jPJ (l (q qTH)) (l jVrV) (l (q (jVU~jVx~wgT))) (l (q (jVR~jVW~wgF))) zec (l (q (jVr~wmX))) (l jViD) (l jVrW) wvA xp8 zfE (l jVrX) (l (q (a (jVx~wi5) (v 0)))) (l FeE) zIe (l jViE) Vc7 (l (q (wkl~jVq~wkI~wrt))) (l (q (jViF~zef))) (l (q (VR4~wgT~jVM~wkI~wrt))) (l (q (a (a (a (a (a (v 3) jVx) wgT) jVH) (v 6)) wph))) (l (q (a (a (a (jVP~jVW~wgF) (v 2)) jVQ) wuD))) qSV xpZ VQE xuE xvx (l (q (wgb~jVf))) (l (q (jVP~wgg))) (l (q (a (a (a (a (a (a (a (wpB~jVq) (v 7)) wlH) jVQ) wgh) jVs) jV7) woK))) (l (o (q (a (zXv~jVc~wk7~jVI~jVv) (v 7))) (q (jVT~jVr~wmX~jVN~jV9~jVF)))) (l (o (q (wh7~jVx~jVg~zco~wi5~jVY~wkC~zef~jVE)) (q (a (a (a (a (a (a (a (a (k 2) jVW) jVT) wzA) wiD) (v 4)) wkI) wrt) (v 5))))) (l (o (q (a (qqD~jVN~jVv) (v 7))) (q (jVW~jVI~jV9~jVF)))) (l (o (q (qTx~jVG~jVe)) (q (a (a (v 6) jVJ) (v 1))))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (wh7~jVc) (v 6)) jVk) jVi) jVe) jVC) jVB) jVq) jVx) (v 7)) (v 4)) jVN)) (q (a (a (a (a (a (a (a (a (VUF~jVQ~jVL~jVh) (v 1)) (v 9)) jVD) jVK) jVW) jVF) jVY) jVI)))) (l (o (q (a (a (wh7~wng~jVC~jVB~wkI~wlH~jVq) (v 4)) jVN)) (q (a (a (a (a (a (a (a (a (k 2) zrc) (v 9)) jVD) wkC) wrk) jVK) jVY) jVI)))) (l (o (q (a (a (wh7~zPt~jVk~jVq) (v 4)) (v 1))) (q (a (a (a (a (a (k 2) qrj) jVL) jVK) jVY) jVe)))) (l (o (q (a (qqD~jVv~jVc) (v 7))) (q (jVW~jV9~jVr~jVF)))) (l (o (q (qw3~jVx)) (q (jVJ~jVW)))))
  (d 38 (wna 0x9583112cc3342b00a8cee7bb089dc768968a452ab895dc6844c7e55521854d838090a0721f6084c662c060e4482ae0612ea036c212101c12378c50340c0100421a0748080110e4346480944a0551c056ce308b0d870180d8442824c18069d121cf042835c0265f2f3fbcfd7f0fc1f74f2208f87e07c9f32f11defe885d3c0b95f21ebe79e61f0f345ba029383dc843ebaa300449f9b40f5624274ef875e41004efcfa80a70e65383109080521f6084c662c060e4482ae0612824a026d61023c62215b2baa8290821b00287efc7caef44af2ef5cb6bbb71d008826d80a32422138784660bc532066a62c8508c9a1454981890101a5401a370cf739bc74a7596c38a727892dde7b86258081132c1407a0a4c17243d4d42e0e58265e50da2981ef178c14f0d0cf14a04de03004c01c270dcc019844b1c0c091a1058830222119060cf0362480251f212518136885d23504e059305c5c3024dc2492ed6a0ac71c8060251a0d87e47ac59c27c42881c0e31) (wna 0x4ac17b106c8538e7ba7193c9d2392c662025313ac89d5093a1a69e38da85901882664380f38df75ccbcba8e8c6c432ba2ea8a74528d8e72fa8b40ae7f0a9d41408184a1d54904a14ca24249819ca940265f24310480d490084812005504042050388381a044914c3a6c3dc445c2e360783a97e37c479bc637c6f29471ad608c2ddd0df1186284a621bf5deba238c40e23f8be2797862f8bd109c969891cb895f4803091927d75d794001884660380f20dd349169949155865048a31006a1ca1b574a1596a042895016ff9335886c853037574acb502144a80b7fc947ef628e60565df8208615c5ee385db8a0085df07df8df71969509ace31a200a0e73beed458028c4ca8541f5c191251fbd9e48e977c8e004425717b8e176cae021771df2e41501b08101289ee5b2003091940803e22f))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨⟨r16,r17⟩,⟨r18,r19⟩⟩⟩,⟨⟨r20,⟨r21,r22⟩⟩,⟨⟨r23,r24⟩,⟨r25,r26⟩⟩⟩⟩⟩,⟨⟨⟨⟨r27,⟨r28,r29⟩⟩,⟨r30,⟨r31,r32⟩⟩⟩,⟨⟨r33,⟨r34,r35⟩⟩,⟨⟨r36,r37⟩,⟨r38,r39⟩⟩⟩⟩,⟨⟨⟨r40,⟨r41,r42⟩⟩,⟨⟨r43,r44⟩,⟨r45,r46⟩⟩⟩,⟨⟨r47,⟨r48,r49⟩⟩,⟨⟨r50,r51⟩,⟨r52,r53⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def wlb:=tree85 d (rL8 [qq3,zYL,qe7,qfA,qsl,qtc,qdT,qeJ,qmT,qoR,qCI,qql,qyb,qe9,qyG,qtl,qL2,qLD,qtr,qdN] qq3).get (rL8 [(uAI),(uBL),(uBg),(uOy),(uCt),(uMi),(uAd),(uJi),(uYN),(uCT),(uJf),(uEr),(uBm),((fun t=>jU (t%268435456) (t >>> 28))),(uGV),(uKy),(uDl),(uCb),(uAm),(uIE),(uOA),(uBP),(uNk),(uCB),(uBV),(uNe),(uJg),(uBO),(uEA),(uDc),(uQB),(uJ8),(uU3),(uDK),(uLc),(uLg),(uEs),(uEJ),(uDG),(uSc),(uC8),(uJY),(uKk),(s 3 10 22),(uGt),(s 3 8 24),(uDd),(uVh),(s 3 10 23),(uSF),(uFz),(uVI),(uDx),(uFs),(uCG),(uWU),(uAB),(uQd),(uBh),(uB0),(uCX),(uM3),(uGy),(uKi),(uDh),(uAz),(uA2),(uDn),(uBI),(uNn),(uEf),(uKj),(uL),(uKf),(uET),(uBW),(uAr),(uAA),(uEh),(uQc),(uER),(s 3 8 23),(uA6),(uU0),(uCx),(s 3 8 18),(uDr),(uIU),(uYY),(uG),(uGl),(uDL),(uGn),(uZH),(uB7),(uE),(uDb),(uPu),(uAx),(uMK),(uR),(uUm),(uGX),(uHe),(uEu),(uBH),(uAU),(uID),(uGp),(s 4 7 20),(uOw),(uJU),(uBk),(uIB),(uME),(uYf),(uFY),(uCM),(uOG),(uUj),(s 3 10 25),(uFy),(uBb),(uMC),(uSE),(uAZ),(uSZ),(uNl),(uEy),(uSb),(s 4 6 12),(uEB),(uCw),(uYO),(uFr),(uMD),(uAC)] (uAI)).get (uAI) 7 5 8
theorem uCnV {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28:ℤ}
 (r0:wdV x17 x9)
 (r1:0<=x18)
 (r2:wpb x18 x17 x24)
 (r3:wk6 x18 x17 x24)
 (r4:wzr x19 x17)
 (r5:ze5 x19 x17 x7 x14)
 (r6:wyq x19 x17 x7 x14)
 (r7:zkP x20 x7)
 (r8:wdH x20 x19)
 (r9:wye x20 x7 x19)
 (r10:wqA x13 x21)
 (r11:wwQ x1 x2 x10)
 (r12:we7 x3 x11)
 (r13:we7 x7 x12)
 (r14:web x7 x12)
 (r15:0<=1+x14)
 (r16:wnY x7 x14 x22 x26)
 (r17:wik x7 x14 x22 x26)
 (r18:weQ x24 x22 x13)
 (r19:wed x24 x22 x13)
 (r20:0<=x17)
 (r21:wdV x17 x24)
 (r22:wwq x9 x15)
 (r23:wyB x16 x18)
 (r24:0<=x26)
 (r25:wgY x26)
 (r26:0<=x28)
 (r27:who x22 x8 x0)
 (r28:wiS x22 x8 x0)
 (r29:wdf x23 x20)
 (r30:wiF x23 x2)
 (r31:0<=x13)
 (r32:wdf x26 x21)
 (r33:xek x17 x15)
 (r34:0<=x23+4*x1)
 (r35:wnn x4 x15 x7 x1)
 (r36:wqo x4 x15 x7 x1)
 (r37:wlJ x5 x22 x13 x16 x7 x1)
 (r38:wki x3 x22 x13 x2 x7 x1)
 (r39:wk9 x3 x22 x13 x2 x7 x1)
 (r40:zbh x6 x22 x13 x27 x7 x1)
 (r41:wjW x4 x5)
 (r42:wh8 x4 x5)
 (r43:wfS x6 x3 x5)
 (r44:wdH x26 x0)
 (r45:wdf x26 x0)
 (r46:wdH x27 x28)
 (r47:wgw x10 x25)
 (r48:wdV x3 x11)
 (r49:0<=-4+(-1)*x15+x8+(-2)*x22+(-1)*x7+2*x12+(-1)*x27+2*x2+(-2)*x25)
 (r50:(0<=2+3*x17+(-1)*x20+(-1)*x1\/0<=-3+(-3)*x17+x20+x1))
 (r51:(0<=-1+(-1)*x24+(-1)*x23+(-3)*x2+(-1)*x1\/0<=x24+x23+3*x2+x1))
 (r52:bZV x4)
 (r53:woo x17 x9)
 (r54:bZa x12)
 (r55:bZV x22)
 (r56:bZV x11)
 (r57:bZV x10)
 (r58:wn7 x7 x12)
 (r59:bZV x12)
 (r60:VSx x1 x2 x10)
 (r61:wwj x10)
 (r62:bZa x11)
 (r63:(0<=-1+(-3)*x1+(-1)*x10+(-1)*x23\/0<=3*x1+x10+x23))
 (r64:wwj x15)
 (r65:(0<=-1+x12+(-1)*x22+x26+x8\/0<=(-1)*x12+x22+(-1)*x26+(-1)*x8))
 (r66:(0<=-1+x12+(-1)*x26+(-1)*x8+x4+(-1)*x5+x13\/0<=(-1)*x12+x26+x8+(-1)*x4+x5+(-1)*x13))
 (r67:zmD x12)
 (r68:bZa x9)
 (r69:wj2 x4)
 (r70:qwK x25)
 (r71:wqL x16)
 (r72:wj2 x1)
 (r73:bZMh x12 x22 x24 x13 x8)
 (r74:qCK x7 x12 x8 x0)
 (r75:(0<=-1+(-1)*x1+(-2)*x2+(-1)*x10+(-1)*x23\/0<=x1+2*x2+x10+x23))
 (r76:(0<=-1+(-1)*x1+(-1)*x2+(-2)*x10+(-1)*x23\/0<=x1+x2+2*x10+x23))
 (r77:xPW x7 x12 x1)
 (r78:zhZ x12 x22)
 (r79:(0<=-2+(-1)*x10+x11+(-1)*x22+(-1)*x13\/0<=1+x10+(-1)*x11+x22+x13))
 (r80:(0<=-1+(-1)*x1+x2+(-1)*x10+x17+(-1)*x7+(-1)*x11\/0<=x1+(-1)*x2+x10+(-1)*x17+x7+x11))
 : False := by
 exact Gap74.uci (jYJ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28)
  (efAT jOQ wtP (l (q (jVZ~wjq~jVf))) jVh4 (l (q (jlh~zid))) (l (q jVrY)) jViG (l (q (Fxj~jVF))) FOr jViH (l (o xNC zpZ)) VGf XkZ Fmm jq7 (l (q xvR)) (l (q jVh5)) (l (q jVh6)) (l jVh7) (l (q (VgY~whA))) wwZ (l (q (jVg~wpd))) (l jViI) (l jViJ) zfM xLl zoO (l (q jVh8)) (l jVrL) jjU Vq2 wzS (l (q (jVs~jVW))) (l (o ziE (q (qca~jVM)))) (l jViA) jl0 jsM (l (q jViB)) (l jViC) (l jVrO) (l jVrQ) qSV xpZ jVhV VYZ Vkc jTp VZw VXv (l (q (a (a (a (a (a (a (a (wmT~jVo) (v 8)) wlj) jVF) wgF) jVm) jV7) wzA))) (l (o (q (a (a (a (k 2) zVg) jVl) jVe)) (q (a (wh7~qfZ~jVS) (v 1))))) (l (o (q (qcQ~jVR~zxP~jVe)) (q (a (jVf~jVU~zpa) (v 1))))) xLO (l (o (q (a zXv (v 9))) (q (jVT~jVC)))) zh9 (l FH6) zh3 zSG (l (o (q VK1) (q Xmk))) zre (l (o (q (jVe~jVH~wgg)) (q (a (a jUW (v 2)) wfP)))) (l Xna) zHD (l (o (q (jV2~zrc~jVD~jVR)) (q (wng~jVB~jVU)))) (l jViK) (l (o (q (a (VJ7~jVV) (v 8))) (q (VTV~jVs~jVA)))) (l (o (q (a (a (a (zCP~jVs~jVA) (v 4)) jVE) jVL)) (q (a (a (a (a (jVN~jVV) (v 8)) jVY) (v 5)) jVk)))) (l (o (q (wh7~jVN)) (q (a (k 2) jVI)))) qlC (l (o (q (a (k 2) jVY)) (q (a wh7 (v 4))))) (l (o (q (wpB~jV9)) (q (a (k 4) jVv)))) (l VNc) (l VNV) (l (o (q (a (VJ7~jVp~jVL) (v 8))) (q (VTV~jVf~jVk~jVA)))) (l (o (q (VPA~jVA~jVj)) (q (a (a Xn8 (v 8)) (v 0))))) (l (o (q (xaU~jV8~jVD~jVR)) (q (a (a (a (v 1) jV7) jVB) jVU)))) (l (o (q (xaU~jVH~wfP~jVR)) (q (a (a (a (v 1) (v 2)) wgg) jVU)))) (l (o (q (xsd~jVI~jVe)) (q (a (a (v 7) jVN) (v 1))))) (l (o (q VJ7) (q VTV))) (l (o (q (XnV~jVG~jVb~jVk)) (q (xuR~jVJ~jVO~jVL)))) (l (o (q (a (a (a (a (a xaU (v 2)) jVD) jVT) jVF) jVJ)) (q (a (a (XeB~jVB~jVg) (v 7)) jVG)))))
  (d 43 (d 50 (uAI 0x8f24346364) (d 9 (wlb 0xa4d8fcf47b774f2f539799ce72794b80094a66e74e110678762f7ec9bcd868f37a7b2e80995a360c7e8687656ea66708292120d83781747a7ca2aa7e0a5751aa943c130513a699149045a8e809857ac379cfe870a3c9973e1ce974665d05d249931e275385629e0c93118809c42409241213f1666cbc31e0c09f468e418048f4851f12f9e0e334221586f721efe5ea759d5a4f00c894a739423d1f80804bbf36383d0a033f6dcf27a9c9e6718cf249de9fa78358aae0931ace782888cc8641bd1aa2182450c04281023318c9a552a64a03c8c2511e3db5a797a9d67569167518b5c69f00e8870616bc678ef4727d6793e7085e3b6b567f4cc8cfe189058234c99610d43f993fcab1c5c23938b80e039381d430e11d9d47239382a2f2e5398681dc501871a3930c70c13b94c30cf657000310ca69d34f8372ce34ba3d1c8c18826703d0de71b4b19c613f2b18cf07c003232b5e1e1d1f2016ce0a313321886ff6f187984de7c0146259d254b978f047808433b33c3d3b383a343e1030b1cba3524622734240a91c03417df9bc30dc66bafac785ea9b565bb68d4bd0a0ad52afc2b0afcb09bc7d5cbeb3d72d23ec9aaab32d30bd6a81284f06421176aae4be92802b42105423b422799bc978cf0c146d190c0271f2287f25f38480fe25f2facd9f6479847df57abcd1a3015ebc64bc7efaf3c2d06ff11eb7a7b08e379b0d368efb030b46c196c442d88ed0d07c7ac47b01b82f1418324c4028c2a8902a905413903c33ae301dc713027482807c9a8f0449d1a9a3113978222e58e01c02e2fc62faae78b22f54dab367df60952761624a452a54b88e3b01900f0237) (d 10 (d 56 (d 6 (jU 4262296 0x3f731ec5bbc01a625c00478f1e37b028bc) (uNk 0x1fbc61e616f7c01462595255b978f042f8)) (d 60 (wlb 0xa80cfaf2f30ac9a9d184a3001673acdab00f0977ae5c82932708109a99a9b2806067860faf2f5384e7413005224b28e758105d204231c7eb3d7cc6705b9d44c01c614aa6c5a5a7d8105d502917e07) (d 41 (d 3 (wlb 0x15211ca19f38f7f3e5f79e177a259fe3c85c0190976387df29702915e4462f0f06fb898bc62d8f4dc215721d51efaab81462a482c0dedc6f8fb62a582884e93a7aa02c6802852a463a78d92b6a1e0c0242a1b86f7c3cf7e675f0c38b4f343be34da8000156ad7871efb4f05012150c837b940d08874010200812088c8090439050021488a0505170b8602c74986c45dd9e9a1f3703316d78b0f17454b8b5b4b8c54a7d05064abac180484c310dee3cf5d27466644a4a3114af3307161db49e1190f1e9bdb4b31212a934ed04c641221a2ed5aa439b32dd0f0b4839b38e06310a01084d808b0bc13849004be98993053bd8583fdf2106d1c620c1182030202138239a3ab8b8c82043b984c39de9a1d87c7d6dbe98e38609be5a321887f1c559fac231ef0500412852c380c044cc6e40d0828283960f0df72848642318142846349413e2020452d068778cb84e1bc724539658cf48e08ab08e14f7aab02805490581bc49023404588b070a0b8238a3a888808a020333984c39c2bb133cf5c75e8d3bb0f343c6348b57428581c7936da7828090a8621be01909909060100a49c81005cc4c4c62c1e1bf05082cb38b86f663ad69f98eb0349ef29ac08214241306f1214f27e6e4a7242256535ca9251a091054afa74c870dc66da93c311ae31) (wlb 0x20951d89d5cf89c44e6847398ac0266383e1401f31e84d4f855c988c431d20182404806224c6012d2518122124d12a4c1304f179cf92c43930f103454a9b6381812686da906464c9942850e7361288f4888ec063084802108ac8c25b12044445c2c0c4646050298b4900d03b9292e1b0e03011321c90311830184818a0a0a0e3998545ddca11f31df9c378f0f16cc593c78c808b4c7be1701042854290df0ce23cff93f9f78f8bf5e763cccaf941423d9785874030951b656787f9f40a3010614302286fe17c3f2fcf09ef12c7f06234e7833c20295a9f7e7f9400b4bfbe41c620c1102030a13821521238a088b0b0c02043b98545de0d111d00820104844c8121097085004524e4a5c5c6059d2c302de9fbc3ef82b58c6f8249802003860bd8821095772884399f67cbabc2632413492a1f6099e853e7926ab0ab0acb3c23e0d862262f0f06fb898bc9c764d37083673184cf7cf61780a315281786ffd560be6fb9f0a5c08522445077dcaaa2a40f9f28dd7e97806211990dc37a11ee8020cb0d80b00751110688cea1c2ce9c252949d040680bb2729c86e57d3ef1f78562dcc3de984e27808038c2dbc842312e84a8f4f7afa38a4a48a8aa4b7018e2b286c082101578a53f97ce1a4c9c01617638661441e79e5f38dc0f09ca7c6473e6cde79f5e8ec7b128e31a8e3ce0b4b1af12738278193928e3395e7cde0787651c40d1f5d9e830e1415cd2aaa284252205cae5b3c1bc8c2c27fca110ca1a0280a50220a0d4a50501c4a85060b054040c0498a619937186cf9b5ddc5ca9b99c496d7a1739c4f06d6d5c637276f0f0c097dfe5e6259b4ad78633704a952bc5b71884049e9ab8a86320428514642841523e35)) (wlb 0x3e3f0621163779a36ee9ab7369a9b7021a9b39ae0b61a62c48c44d830090a86a1bde9b08dd10c122860214285043424479973650204498273defdb3f3dbcf27eb9f26e79f3a8dc9a1276704ff1e2a5392a5710199e712456f93a327246af02d2716b00d572db08487b9492a0308f5a7a673ff2fe1c845c25b723124612701321f053c2ed130eefc97c07251f55f9c379f1e4c5c19c838cb4c7bf160104284c260dee871e7ce7cfafce39e0dbcb58ff1c14b55b1349cc37ad68169df9a5bed8f3a33fc9f186593e324f46c300fc31106ef0a0b39d32ec84a80c55ea3897462683e5c3c5c454876a83c1d0be9f7d1fc27b3ecca79729ecd2cb3c404334f3332de4c4fa9324b61a1cf757e3be727d6793e72cf59e00169d965f8c1f70d85b0acefc14a2a032115b8d53e2ebf7f23e461db83e9d3d3af8f3a605d174e2f7ced80c4eb9118a7f4166f91542083b1410c3c09190fe57e12806f8785c29d08baf97f7ee57d59b84f6e56a655e50515a7595938589f54946c3239eb4669d17afefb9f461c17ae4d59f5020b93279cc2fb0a0b938191b78e4d50432621206e040e385028524f41833eba797afcc29c67999655694eaa9d4703832730e1767a11447a7cfc1c8e361f9bf1beb8f3d79f88e3f87eda748e9a379830b27e5976f5ccb79e1931b0d8db862385ef662333a65668319b5d03318c061329e7dc34566f33d86230d838090b87c1bd523a30185ec33f7e6d8b978da4aeba6dc8412b612c3e95d37858a543c3117e37d386031af8acdcfcfc271f9e1cda7456a4085c7871ea6cf9f3e5f9e1121b0c4d38e0edcf9ae266e2e16da706b70c0c962e1efb6b6aeee4e0d0cd86667c546bcf5e9cb13c4e4ab1f6147a79021909cd3ebd5ea76f91c4486c3634f387deb89978b85c39e9c1adc303258b87bedadabbb938343361919f32e50d245ada3f8fdfb8787838897978b9f88b809a0202baede0c434261906f3320197dbe278c133e64743012b50b6713e2a55811197921783e75f99f0b8fc3ee5cbbf0864f9a3ee17af97eca2e7c0bc1b996697d3ba777f1b3ee335bab3845e61d363a1d1cabc0518a150c4378619f7bc4c3389e4c247a7ccecd253030a44c78fa8b16cca799e7170d86e0bc57ce7fe70ae3c1c0cf7a574ea9ea0a11838bbfb3b272de5794546c1ca465c3d0de4f)))) (d 73 qdT (d 52 (wlb 0xa44ad202247427a15fa3d2db984a92a4bc09a32ef1318a5982b0906383153d65e60274ac461e0c7c118c5e237188428fdc2486c88a1124681022a0988462d69122410301cac2846e18d0de6f187989eb085220f002d21f98e52f202121e08225341806f1a1bcde30f31fc4f08c0058de5294bc4081b09117bf03393ff9e99f2ede1ea32599c4448f49f4194d195f3389b93205c89d9a5a61c0dfe1e7ae4e8095884c3d603413829f0b03790202743e182ae1df28316149538e082910455aa662e41014290a05008035321a06f2787bf2e171785ceabc3c61841062bb5d4f51bc6049409ab80c50bc0196734581283cab15a462a4740a041040ff39faf1bdc8f32ac7a4d189ea748c351a9a34dab0149d770723ffc9e96dcc812b128803c1e1d412a47ae9981b9240a8ff89ffd84f6ed68b7441a3cc6828b91a6416448e5a7a609c4304ce586a7dc307c379bc61e654fb18d220f0004eb0f7a143de4042c3c1044a6c330de7c379b3871e1da3c722a20e0049e8a79f790455008125361786f0223) (wlb 0x4b373a4c3f063e119bc239e8f4499423b1ec4a3c8ec51d0c520a3a6828f443aba5a2e8e0720bd088f9162e4328d231089e19a91181a57f9bbe7d4acbd470ba8d54b6d4db5b8a4e8a67c39636152b7425406c8620638181a484d80c30c889122851e010891130a11b8c9640638181a282da986220589224f0c28440504e7bd48f181468140a8984594a14438848e8589982455e89a40430101b4a410915506145400e2972c9c762b02133d0250566581283e61ea69b9faf3e4e92f16ae203ace4b8c0909e7cfbc2454ea80d3ffcbb2ecf24b09acb11394440c538bb6b3f130138af4275f90832723aced529f116578014d2a344ecd162a00f1f8269d8506c2e1aeb55019b20a75d711c11c540d1cb1456041b3f0c1d53f39b17a1808112426861a04450b47260e2975a8424f188a340a054c866a4101250a25062626f821414661728f8ed3d6e3cbf3c3ab26a3fc1a42e3d28f5366cf99218c58ac2a0c943e77b56f1f2fe7c3d5cdacab87462f1f477373f31a1c5958d8609fc307234a0710c230b0cc4613098bc6f931bc462d1793d82b4ee5d37066242444c0726f2c9c762b02133d0250566581283e6a51c9f3fef93e4ca3ebf38e7ae5903c93e38f3a9d89a4e61b8539d0304bee7d5fa7425c183e39fb106579e1c1c48935c14fc00a3342a1806f0ca74cf0e5f09d789f8f1233f932124042863cd54004d5c1082225500d92b8a74af0e5f3c89ca7827363f73f120213f04eed0c4cd9c781112d806c95d4aa03211e3cb17110d0701864353f706183493d2a13afdcb704491604a0f0247)))))) (d 55 (wlb 0x929474549e846f986040c0674a606012616211138a600898b83211c9d7e8c74ae51ebccd1f4bd14434d34c3130fbf478542bdf26bb303e0fa6318a558c3f03c1a61efc9af7345ecd28214b2d71c3f41e0a3261c1186f9c9e1009bf90c10606ea983362e253006d839e1a3f596399062a1c1aa0020918583a1be4d811d053c0a5fe28ec21d65c850a25406af754689a5f1e8234f589e3048f98886478633c0570857383210cd7ded3f8be38914e43e04c8f282455a45f05a1850bbd2a152256901123830beecdf5cbe72571ec991e4f4c700009bef84db5c0522bcbdd37acbcc8967c01e0f0ea1182df781b940240cf34a4be3d0451f13c6099f33110c8f0c6780ae10ae70617b7f796158eb9bc2e523de19c68aeb03d2e410ef1364780bd6f8f3d7ba347979912cf843c1e1d40205bef0372004e31cec021344d3954068a3453f8bc66b90052e18230c30a28acbcfe308d6bfbdaf90104904114f2182051458341bd0c61aa31aa681401dab44d3954064a8630d518d5340a00ed54a684308a90421900c59ea80cc509d069a8388554841804122633037214021306257804632600a8bbaa313e2ce41e21780082e7272005963ce4d1cf2c8c1ba03c381110600188ba3414018454a04c1bd5109d89219a286813a2428e7a30548fa93255) (d 50 (uAI 0x8f24346364) (d 6 (wlb 0x6c145212428237778c4f18267ccbb0221a3c7193c017ad44a12bcfccf6397ce18f7d3e554a5563a3a3e95f0876a2970a027892141b9dec37b15e6094c7c98798de0796a89c0410a130a03783139ac060b00600c6c19806081278602048c061188602a6fcb00782d4a82a26187ef1c837cc5caf970b3d7df71726310be98ac5d5d7e9ee2af911a5d1d373c1ca46603f0dea5382484a80c4df922e202a0ea08808670f860ca4f6dfc7862f1824a07aa18a013d178432c830896b8ebf3358499848221e095d204922b94ccad2f0280d488581bd6fa8f725c817c5c246472ebce5e01c77e2afe3b30b15e2c14d7cb14310950b23a9b52bca94a0aa16bb712948e9a960855cd0317ba12a033dbbfc3178c12940f4072152524178432c830896bb6bf508642054380ac0288ea548992a970200d490501bc8e9a8571152a40941075e837eb59708e0807a247010427e8dbb389748c23a143a75406949cfae44e2273413d62072099264e0f850085cfa13d3f1f178c16b04e00a44704608e0797b78be8a0099cbc88602024821b050410216ac58b181999842e3c1908b58e060698131246298643041b6381198322c2511e359c9e3214205b4f55e5c828b3d4a30a53c43e5c73c05c207c2f89413b2940442a210358c22218080924265482120408112f1c9842e3d1f36a3f3d846c7118463e9f4e444691384633cb931d69ae3c313bf31a40430101b8a4109150860c28c0e297363088860202498b904245d4b065c3bc7a4709e138408e048569ceb17c038dfca9224243b211c28b00126ef400d7ee4e089c5644d6ad849e2889c026b8204061e130c77f7a7c23f1979937b9c69f38d383194a04d8f09463a12a0339604d031c0cd2136cc581122548e144889846dbff3d2c4e1198e118087ccd1d01194231475266394e93acc2e6cf12b46028680a00911842c5082853461a0b098c1335f9488414944ab214541414246061abaa0373aae1ba05924c4302003dde1601845098421bc79d6bc37b117254d30d130124f7bd170104284c270de21b543010124c5c82122c5c4a600db0724a090c50b902da7ca2959e48f2c18128988e00271a392d3838d1c1a817b25e08c8562459598223c114294ab4769c42467e5d42a58214e852a14209337a0549702b00604884023804293f004a307997cea0a4a8103023a0a4824c9d5cf43f09c217869a92544cd93b3a34349a02363e5d) (wlb 0xd829293a96488c8644844642480a447529c12429b1bf4c470403d11816e1011c7f26314c0fc3f91b4dc88180201470440b11802140ab202c90921bad9c0642129a75d4fc4e2f9c3cb93221c78910581a367c956613407dda4198b90a10317b89214d6dfac8b880ddc2208b908230b11c885308217956a7d33178c237bc3149e51031832fbcab9848b5d6a909404d412924e89e88964519c260458bafc645b28d84509e790a7362f430102a208c8a0425ca4124581c52e0cabcb17219487519001085c5860cabf2c415dfc207947178c604323a6aa29a4fd308d9f8b0f6c7ed058681a083d12c5a2404190500d828a4de2422306107e712910908c9c860901058998186afb49e485ac2c6c4cc081c7e6c9115169914d256004a0bc12faefc63c18a6ba31a94132c6174d271a485204b03e7262a888602047110b4628163182e41c52e0cdde26408d14040890a1420a91f948e9a960855cd0317b9773e3b1e2b963c19106312072025592cbe314984f01c18490b197a9ce35852ba63a784b372f2e692833c227fe619e496786a868ae4c353a316d6789c6b1429e0a3232e1686f44d09c85385414610c4e094a71312f0f08033aa4a675e8d3831e1e6878c6916ae850b17936da7828090985a1be533af469c1930f343c6348b5742858bc9b6d3c140484c2d0dee8ed291e9aa082488652424809327129e5292d1141a80bf1a1193a572842ebaf4287d052e22822ba37d7ca02a7ee3ebd20b2430c101b247e0278238829be021e012b97a017c642a8e4b312107dd5ab128c82659723000ac3ab562e58f05012980e037df4fee7e2daeb65d4d9a3002b94535dfa6133004cf3e5d010d291090b58085010589981a7df3d40a525a22831f8c164e4e403ce9d8918551d81013a387844f9d7c642a8e4b312107dd5ab128c8265d7889002b0e7d63c1404a58340df6149cb8d9276cb496b44948c114a0e3df226401123d086438201026905debc1af11a190a3909202071d0902748d0ca484901038e5b)))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,r16⟩,⟨r17,⟨r18,r19⟩⟩⟩⟩⟩,⟨⟨⟨⟨r20,r21⟩,⟨r22,⟨r23,r24⟩⟩⟩,⟨⟨r25,r26⟩,⟨r27,⟨r28,r29⟩⟩⟩⟩,⟨⟨⟨r30,r31⟩,⟨r32,⟨r33,r34⟩⟩⟩,⟨⟨r35,r36⟩,⟨r37,⟨r38,r39⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r40,r41⟩,⟨r42,⟨r43,r44⟩⟩⟩,⟨⟨r45,r46⟩,⟨r47,⟨r48,r49⟩⟩⟩⟩,⟨⟨⟨r50,r51⟩,⟨r52,⟨r53,r54⟩⟩⟩,⟨⟨r55,r56⟩,⟨r57,⟨r58,r59⟩⟩⟩⟩⟩,⟨⟨⟨⟨r60,r61⟩,⟨r62,⟨r63,r64⟩⟩⟩,⟨⟨r65,r66⟩,⟨r67,⟨r68,r69⟩⟩⟩⟩,⟨⟨⟨r70,r71⟩,⟨r72,⟨r73,r74⟩⟩⟩,⟨⟨r75,⟨r76,r77⟩⟩,⟨r78,⟨r79,r80⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBch {zF zH zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zl zm zo zpi zth zv zy zyy zzd:ℤ} (st:uev ze zi zb zH)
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
 (r23:zlZ zpi za zi zm ze zh)
 (r24:wlq zpi zT)
 (r28:(zg>=0))
 (r30:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))
 (r33:(((zb=1)/\((za=0)\/(zm>0)))->((zm+1)<=(zk+(2*zi)))))
 (r38:qbi zpi ze zR)
 (r44:zA8 zX zk zH za zR)
 (r45:zBK zY zo zg zl za zR)
 (r46:ztz zU zo zg zT za zR)
 (r47:zuJ zZz zo zg zyy za zR)
 (r48:zr4 zX zY)
 (r49:zqB zU zZz zY)
 (r56:(zy=zF))
 (r60:(zyy=zzd))
 (r62:(((zR+zT)-((zR+zT)%2))<=zv))
 (r63:((zU%2)=0))
 (r64:((zZz=1)->(zX<=1)))
 :0<=(((((((((0+(1*zk))+((-1)*zd))+(2*zo))+(1*(za%2)))+(4*zi))+((-1)*zb))+(1*zyy))+((-2)*zT))+(2*zv)):=by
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
   wri
   wlh
   zas
   zjt
   zaL
   zkI
   zaD
   zex
   om2
   om2
   om0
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
   (wz1 r23)
   r28
   (zEO r38)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (zca r47)
   (wvG r48)
   (wsB r48)
   (wjl r56)
   (wjI r56)
   (wjl r60)
   (xbR r62)
   (ww9 r63)
   (jCO r64)
   (by clear*-no;omega)
   om8
   (by clear * -;omega)
   (by clear * -;omega)
   qlc
   (by clear * -;omega)
   zRa
   xwk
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
   wlh
   zha
   zdr
   wqV
   zde
   zex
   om2
   om2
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
   (zd7 r23)
   r28
   (wzt r38)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (zca r47)
   (wvG r48)
   (wsB r48)
   (wjI r56)
   (wjl r60)
   (xbR r62)
   (ww9 r63)
   (jCO r64)
   (by clear*-no;omega)
   qlc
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
   wlh
   zha
   zki
   zdr
   wrT
   wqV
   zde
   wrx
   zex
   om2
   om2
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
   (zLe r23)
   (zd7 r23)
   (wjo r24)
   r28
   (wuc r30)
   (wzt r38)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (zca r47)
   (wwh r48)
   (wsB r48)
   (zkS r49)
   (wjl r56)
   (wjI r56)
   (wjl r60)
   (xbR r62)
   (ww9 r63)
   (jCO r64)
   (by clear*-no;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   xMb
   (by clear * -;omega)
   wui
   (by clear * -;omega)
   qlc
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
   wqp
   wri
   wlh
   zbn
   zfj
   wyF
   zlV
   zj4
   wyR
   wqM
   zex
   om2
   om2
   om0
   (wtJ r6)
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
   (wzG r23)
   r28
   (wrY r30)
   (wzt r38)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wkB r46)
   (wll r46)
   (wvG r48)
   (wsB r48)
   (wjl r56)
   (wjI r56)
   (wjl r60)
   (xbR r62)
   (ww9 r63)
   (by clear*-no;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   jl8
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   qlc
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
   wqp
   wri
   wlh
   zbn
   zfj
   wyF
   zlV
   zj4
   wyR
   wqM
   zex
   om2
   om2
   om0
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
   (wzG r23)
   (wjo r24)
   r28
   (wrY r30)
   (zOA r33)
   (wzt r38)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wkB r46)
   (wll r46)
   (zca r47)
   (wvG r48)
   (wsB r48)
   (zkS r49)
   (wjl r56)
   (wjI r56)
   (wjl r60)
   (xbR r62)
   (ww9 r63)
   (by clear*-no;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om8
   jyV
   zdw
   om8
   om6
   xMb
   zcE
   om6
   jvf
   jBz
   zdw
   (by clear * -;omega)
   zNY
   (by clear * -;omega)
   (by clear * -;omega)
   jt3
   wui
   wuk
   xIg
   wyV
   wuk
   (by clear * -;omega)
   xd2
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   qlc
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
private abbrev zTd:=(uUi 0x54041580b4ec8041e4712)
private abbrev qVA:=(uDh 0x4444020118806831)
private abbrev qNS:=(uAd 0x1fc8d5f417c5c8f2f73a47a31688d91b04a94f13477766e)
private abbrev xtC:=(uA 0xb34047)
private abbrev xN7:=(uAd 0x1fc8d5e1761e5c8f2f73a47a31688d91b04a94f43477766e)
private abbrev qX0:=(uA 0xad404b)
private abbrev xR1:=(uBV 0x9d0ce10b75e80264a4c93f4f3d22600a2a)
private abbrev jIN:=(uDQ 0xfd35e21210eb11e5e993423d18b44692d0852b71d3470209ea)
private abbrev qsE:=(uAF 0x4024a8041100809a)
private abbrev qOW:=(uUi 0x3bb87db0a04c43e046035639)
private abbrev qMe:=(uAB 0x4a4040c020743a22)
private abbrev xTu:=(jU 4262665 0x3349787c44140135)
private abbrev xqX:=(uK 0xb74045574040)
private abbrev xlQ:=(d 88 xqX (jU 3150603 0x3872d0092961632766f2))
private abbrev xSm:=(uP 0x485691fd0)
private abbrev qVl:=(d 88 xqX (jU 5247757 0xf873b7062d399b45c609793bcbccce))
private abbrev xPu:=(uP4 0x9acb0923208a33d003213abd32)
private abbrev xs6:=(uFx 0x73e6c056fe2442a6dcf89b12)
private abbrev jKz:=(d 7 (uQV 0x3f9c3be558474be32684f232811bc38ea3d90d628e985f7a1887408442ea) (s 3 9 27 0x41326c23048584211104d2058489e0f2727d32025211060d90ca241291272))
private abbrev xQ9:=(uBW 0x7f29549ebca4b91d414acb447a9168a53364294f2a3ac56e6e)
private abbrev xMH:=(d 65 (d 16 (uCb 0x2684810e020c502042888a6486193686c1b1c) (uP 0x2b48aaa50)) qMe)
private abbrev xAK:=(d 16 (uCb 0x26868701062810214445320466193686c1b1c) (uP 0x2b48aaa50))
private abbrev xrD:=(uCt 0x9740104802510880530a)
private abbrev xqi:=(uA 0xa54053)
private abbrev xOm:=(uK 0xad4045564040)
private abbrev jeX:=(uA 0xb8404c)
private abbrev xvA:=(uDh 0x4404020118e44e29)
private abbrev jnx:=(uAd 0x11bebcf7efaf8b91e5ee749f462d11b189b04a95312c73766e)
private abbrev xFZ:=(uB 0x5150087)
private abbrev xUR:=(uKs 0xc6f7df5e2c8d5e0d0e05f442845393936793698c0cbdf84864136)
private abbrev jbq:=(uHR 0x207004060a290a2241900a28882a142242)
private abbrev xBo:=(uGV 0x25d87076118244c110888241c482e1221b380a53829900983e72)
private abbrev xOj:=(uDr 0x1a6573c3f8ee2f9fcc15c6c5d7e9b80caf4f8e81327a)
private abbrev xDS:=(uGu 0x305e3bf3e4ea11c5d65a2687a5c172fd3480202f187b0d21327a)
private abbrev xqg:=(uKC 0x474a23842215111013852a)
private abbrev xW2:=(uAG 0x3efce5808a92a09ebe21974063e83dcba126a)
private abbrev jvF:=(jU 6359572 0x4117efc32e416c3cc7c47514dc74f4434b09)
private abbrev jz2:=(uKe 0x11b23cd80b44d0d1c5e033)
private abbrev jCN:=(uJU 0x63e21e6e217633a4e8e87a3e847c13)
private abbrev jeK:=(uLc 0x15b0e0f123048982211104838905c244367014a7a40260c9209872)
private abbrev xCi:=(uJ9 0x7b61c1f64609130442220907120b84886ce49e900983248288205272)
private abbrev xRz:=(uCt 0x9640104802510880570b)
private abbrev xIM:=(uA 0xa54056)
private abbrev jqo:=(uK 0xa54144594041)
private abbrev xMZ:=(uP 0x2248c1952)
private abbrev xrB:=(uA 0xac404e)
private abbrev jt8:=(uAk 0xab226010312f82717112794d4112)
private abbrev xPC:=(uDh 0x40c5a201008c7233)
private abbrev qpy:=(uMQ 0x2326fcfaf17c5c8f2f73a46d18b446c626c12a526268e6866e)
private abbrev xFk:=(uB 0x5050087)
private abbrev xBJ:=(d 74 qpy (d 7 xFk (uKs 0xc537df5cf2c8d5e0d0e05b4428453939367936a8c0cbe784864136)))
private abbrev xS5:=(uEB 0xc242a0e0680c09019ac06031500116198f0282301a46282)
private abbrev xN4:=(uIf 0x1353bc2f4fcecbf0dd2480393041457aff767a)
private abbrev xPt:=(uAF 0x4b10280229048057)
private abbrev qVy:=(jU 6427291 0x52fe1f87d88e984e993426922b0acbea74810998e18752243d05d0ea)
private abbrev xGy:=(uHR 0x20b004060a29082241900a289832182242)
private abbrev jKu:=(uBh 0x234dfbebc5f1723cbdce950f462d11b0f360952a6268e67e466e)
private abbrev qZG:=(uJ9 0x19483b0cc1216108444123da40b0913d9c9f8da900830c7a884491272)
private abbrev xKQ:=(d 73 (uR7 0xb5dec014d3c048446228df1822) (uFy 0x27b5f3d5e305c9f3c35ca0a019a008afef072))
private abbrev jp5:=(d 38 (uBv 0x40a1c020614a441243224355825052463122) (d 7 (uQW 0x1ffe443d611d2f8c9a15c7919408de3f51ebd0d628e185f90c43b9408442ea) (s 3 9 28 0x83b03246090b084222091ed2058489ece4fb6404a4020c1321947a241291272)))
private abbrev J8:=(uAm 0x3136e216e9de69e8b1eac7a577c91366e2a)
private abbrev J9:=(uD 0x17902d)
private abbrev JAA:=(uR 0x9240c02061522b8721)
private abbrev JAB:=(uAc 0x24e80411008092)
private abbrev JAC:=(d 64 JAA JAB)
private abbrev JAD:=(uZE 0xbf77cfa78befa3d748200e6a0018bf9)
private abbrev JAE:=(jU 5313166 0x4e596464114b67a006411ae5d31)
private abbrev JAF:=(uBc 0x60c49018020305244015414c241)
private abbrev JAG:=(uJo 0x159dfef0e0bc71e044c4009b97362cb0d2524dcf93f4c189b1)
private abbrev JAH:=(uDu 0x563cad7e4b9261d8c138d305313a518464783e57cc5d99e505079)
private abbrev JAI:=(uB 0x5190086)
private abbrev JAJ:=(d 78 (uK0 0x11fb7ec9b11d5e9a3421e8ca08de1c74215e93631c317cfe9) JAI)
private abbrev JAK:=(s 2 9 24 0x80b04c1216088844134816122783c9c0cafb094804181241284a71)
private abbrev JAL:=(jU 4229775 0x3c736050e7e40120049cf03)
private abbrev JAM:=(d 80 (uNm 0x2d7a305f4746c0453f424507e279c6921) (uQF 0x13ab637d7a5c8eaf35a4e12b9a6c20a4263c78a4523e3b7d42824d))
private abbrev JAN:=(uD 0x17902f)
private abbrev JAO:=(uK 0xa04045524040)
private abbrev JAP:=(uW 0x8c40c020615121808889a2)
private abbrev JAQ:=(uA 0xa84047)
private abbrev JAR:=(uOx 0x10c4060080c145b9480318441ce342)
private abbrev JAS:=(jU 4199053 0x3576665822a71c445d1b9f666)
private abbrev JAT:=(jU 4229647 0x74d8147764024180e7985)
private theorem jLP {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) -> False) (r:known c (follow g i true) -> False) (h:known c g):False :=
 (choose h i).elim l r
private def wd6:=tree85 d (rL8 [zTd,qVA,qNS,xtC,xN7,qX0,xR1,jIN,qsE,qOW,qMe,xTu,xqX,xlQ,xSm,qVl,xPu,xs6,jKz,xQ9,xMH,xAK] zTd).get (rL8 [(uD),(uAA),((fun t=>jU (t%268435456) (t >>> 28))),(uNm),(uY1),(uEA),(uMK),(uJ),(uHh),(uWL),(uAm),(uNq),(uLc),(uDm),(uP6),(uMG),(uDx),(uAD),(uGl),(uAU),(uJV),(uCt),(uA6),(uU),(uAZ),(uK),(uE),(uYK),(uAB),(uKe),(uR5),(uAC),(uAk),(uEu),(uFx),(uAx),(uAG),(uN8),(uCw),(uIB),(uEH),(uSc),(uI4),(uOw),(uHU),(uUi),(uI),(uAV),(uA9),(uBi),(uUh),(uBV),(uKu),(uFl),(uGV),(uDa),(uQB),(uP3),(uNl),(uF1),(uCA)] (uD)).get (uD) 7 5 6
theorem uClG {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29:ℤ}
 (r0:0<=x21)
 (r1:wpb x21 x20 x27)
 (r2:wk6 x21 x20 x27)
 (r3:weu x20 x10)
 (r4:wdV x20 x10)
 (r5:0<=x22)
 (r6:wiO x22 x27 x10 x8)
 (r7:bZx x22 x27 x10 x8)
 (r8:weu x22 x13)
 (r9:0<=x23)
 (r10:wiO x23 x27 x10 x18)
 (r11:bZx x23 x27 x10 x18)
 (r12:weu x23 x14)
 (r13:wdV x23 x14)
 (r14:wdf x24 x16)
 (r15:wdf x24 x17)
 (r16:wfS x24 x16 x17)
 (r17:woy x3 x4 x15)
 (r18:we7 x17 x11)
 (r19:web x17 x11)
 (r20:we7 x8 x12)
 (r21:web x8 x12)
 (r22:0<=x8)
 (r23:0<=x18)
 (r24:wik x8 x18 x25 x28)
 (r25:weQ x27 x25 x16)
 (r26:wed x27 x25 x16)
 (r27:0<=x20)
 (r28:wdV x20 x27)
 (r29:wdf x19 x21)
 (r30:wgY x28)
 (r31:0<=1+(-1)*x0)
 (r32:wiS x25 x9 x0)
 (r33:weQ x2 x9 x17)
 (r34:wed x2 x9 x17)
 (r35:ww0 x27 x20 x10 x8 x3)
 (r36:whN x25 x16 x8 x3 x13 x2)
 (r37:0<=x17)
 (r38:zeS x16 x20 x8 x2)
 (r39:0<=x29)
 (r40:wlJ x6 x25 x16 x19 x8 x3)
 (r41:wmP x6 x25 x16 x19 x8 x3)
 (r42:wki x5 x25 x16 x4 x8 x3)
 (r43:wk9 x5 x25 x16 x4 x8 x3)
 (r44:wj1 x7 x25 x16 x29 x8 x3)
 (r45:wfS x5 x7 x6)
 (r46:wfS x6 x5 x7)
 (r47:zB4 x16 x3 x14 x1)
 (r48:zlb x9 x24 x1)
 (r49:wsp x3 x4 x15)
 (r50:wgw x11 x26)
 (r51:xFy x19 x9 x12 x1 x26)
 (r52:bZV x11)
 (r53:bZV x9)
 (r54:bZV x12)
 (r55:bZa x0)
 (r56:bZV x3)
 (r57:wn7 x8 x12)
 (r58:bZa x14)
 (r59:wn7 x17 x11)
 (r60:bZa x13)
 (r61:wgM x10)
 (r62:Xfl x22 x13)
 (r63:bZa x15)
 (r64:bZa x3)
 (r65:bZV x1)
 (r66:wj2 x2)
 (r67:wgM x7)
 (r68:wqL x2)
 (r69:wwj x16)
 (r70:zmD x16)
 (r71:wj2 x9)
 (r72:zMg x24)
 (r73:(0<=-1+(-1)*x1+(-1)*x9+4*x15+(-1)*x20+x21+(-2)*x26\/0<=x1+x9+(-4)*x15+x20+(-1)*x21+2*x26))
 (r74:bZV x16)
 (r75:bZa x2)
 (r76:wwj x1)
 (r77:wgM x2)
 (r78:bZa x10)
 (r79:bZa x27)
 (r80:bZa x17)
 (r81:znd x25)
 (r82:qwK x24)
 (r83:wv9 x9)
 (r84:qSY x1)
 (r85:bZa x26)
 (r86:qSY x16)
 (r87:wn7 x25 x9)
 (r88:(0<=-1+(-1)*x9+x16+x20+(-1)*x21+x25+(-1)*x27\/0<=x9+(-1)*x16+(-1)*x20+x21+(-1)*x25+x27))
 : False := by
 exact Gap74.uci (jYd x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29)
  (efAb zfR (l (q (VJj~jVX))) (l (o zpZ (q (Vv4~jVm)))) juF qJg zcZ (l (q (a (jVO~jVm~jVB) (v 8)))) (l (o zrf (q (jVb~jVX~jVD~jVA)))) VUJ wv8 (l (q (jVU~jVm~jVB~jVZ))) (l (o ziO (q (jVR~jVX~jVD~jVn)))) (l (q (zMz~wiI))) (l (q (jVR~wiA))) (l (q (jVp~jVc))) (l (q (jVp~jVT))) (l (o (q (jVf~jVr)) (q (jVf~jVg)))) (l jVjf) (l (q (jVT~wf1))) (l jVjg) xIk xrT woe wtP (l (q (FZW~zco~jVu))) (l (q (jVX~jV9~wjk))) (l (q (jVm~jVv~wiR))) ww3 Fdj xRt xdS ws5 (l (q (a XbS (v 0)))) Fdz Fe9 (l (o (q (jVX~jVl~jVD)) (q (jVX~jVl~jVA~whD)))) (l (q (a (a (a (a (jV9~jVr) (v 8)) (v 3)) jVL) (v 2)))) wwZ (l jVuK) znY (l (q (wkI~jV9~wjk~jVh~wf8~wmg))) (l (q (wkC~jVv~wiR~jVi~wgA~wmY))) (l (q (a (a (a (a (a (v 5) jV9) wjk) jVY) (v 8)) wj3))) (l (q (a (a (a (jVE~jVv~wiR) (v 4)) jVA) whD))) (l (q (a (a (a (a (a (v 7) jV9) jVr) jVw) (v 8)) (v 3)))) qxf qxq (l (q jVjh)) (l (q (a (jVC~woK) (v 1)))) (l jVji) (l jVjj) (l (q (jVjk~qKo))) zh3 zzr zre zMV xRX (l FHL) zIH jVjl zjV xIz (l (o (q (qEW~whA)) (q (xmi~wir)))) zKs qo0 xEO (l VNL) (l FCu) jq2 (l XfZ) (l (o (q Xnx) (q XaO))) (l Flt) (l (o (q Xj9) (q VA7))) (l (o (q (xaU~jVC~zu6~jVl~jVW~wuu)) (q (VOU~zxj~jVS~jVx~wtZ)))) zSb qAx (l (o (q VBv) (q FuL))) (l FZv) zRY (l VSD) xll (l (o (q (a (k 8) jV9)) (q (zfw~jVv)))) (l (o (q (wpB~jVp)) (q (a (k 4) jVf)))) (l (o (q (a (k 4) jVC)) (q (a wpB (v 9))))) (l jVuL) (l Xav) (l (o (q (wtS~jVr)) (q (a (k 5) jVc)))) (l (o (q XbS) (q (xrW~wgb)))) (l (o (q (zwj~jVc~jVS~jVx~jVv~jVm)) (q (a (a (a (a (a (v 9) jVr) jVl) jVW) jV9) jVX)))))
  (d 52 (uD 0x1398b3) (d 53 (uAA 0x94404025202036) (d 46 (d 54 (uD 0x17d035) (d 16 (d 55 (wd6 0x223381113602b6654031e2efb901849078381772167e740e322f413842dd7a00992932d0e9e7ac5c01454119bd6839fd35f0dda33e2f23e5f79e98f4716c476a37014b6e3de8c8c2384537839479d37a6a0490944212811020310303c5121024cdc16102198a0bd0efb7103ab90592391f0474022d5713624101fdd0abf070961b7085baf40132525bd3df02d4915040575a3a4fa6c05432454c30360d8269237182e001f4899457e158ffe4cb1304d8c82224b10f402ea9213afa8213b8b3f3a0719170304e10b75e80264a4cb3f4f3d62e00a2a090deb4f01d02ca1e1846090b08422209a40b0913d1c9f6da908830f1089224e41b19c68927d363d8648a98606c1b04d246e305c0002a44ca2bf0ac7efaf114b90592391f0474022d14f136241017dd0a873c13932c216ebd004c9493db69efac5d15040577a7e5a22dfd67c38b021ee05f78f0570ae0dd7257acd91342f4283217a378e1b13df3280445800a2309c04718664b8c1c23814c7e781ab4449f4d823d922a6181b06c13491b8c170004a91328afc2b1f9f2794232b882c4e10f4046a0265f103c3776781af4f86700208020c4818514c0a0c2248062ed966884130bdf968485fb541258029310f81183c6b60f0684e06e3c0600bb179ead6245a2c45b1e109e8200f9c7378c2ef66574c43d3bf782d028c90704217226c056fe80029df72030920d0642e4b) (d 35 (d 57 (d 58 (wd6 0x1e0103a950700818530490104890d561d4148c488228f8d0e75e6c056fe24423e5ddf8a120622e34120a0ca39924af569fa094ca399676846b8fc69e6bf2e2214016a0a215140d05e61f1707777937e3cbdfaec49e0057cf81e87c5432511e4021080404988028af9a8cb05a363a644220614d342150598d720720ec6123a42022d91088185299ce888147fc44e2e5a93a05656ad44949dd9c1030f79e53644220614a64404122498d220698f4169a93a0567f120012776e40b3be8a920105d52a380a6bd354202e20e0103a1d11020e7aa5f7453f8900093bb72049bf590280c4bf200535ebac2011dce015e080c67b15b644220614a67202020498d220698f0098a0104402022620092fd05b90c4a9062b621020411959a481c5be1f7af1f110a0093d082085450321743069c81a00804210080b40a2be1d3f03401008420101681457ad80c7e8e0cb905b30787c48e616205a63e10610a9109c2eed04a6121a2230b95dbf5f6fa3c5e9f675cc2278002d7c39e82453c748202322a1a0e01031289725910309f924a64787c9e2efa7d9da1402457f40a2251a1085d0c55e5d7cbbe3df8f2f9f66bb1278011bbe19f046276644f35f97110a00b50510a8a0642ec31bd78d1e30ba7ad34c504708205e7c3e411a5f33127b16f939bc442802d41442a341d0bdc7e1e3cc4de62f3d5e7284e2105dfd020894904c1730f99722c5cccc2a0f2a00b50410a8f07c2e5d) (d 11 qX0 (d 2 xs6 (uAx 0xa341c020614c1240412242568350563122)))) (wd6 0x2414194732cf56c1296a0b)) (wd6 0x11d059f9316a4d3f1cc5ca4748c3c3c0e60e60a69c8e71800514802001748a6096751c1cd8c85081575a92147e36e8c610220830204c80478104952edcf87662482aa795924ab538e0dde4b3df4fb29504cb909103cb4d764c1051de9f9e03859ded9ed58d384f51054824663e2b4cb7e499178100485c2f0b8de61316f898a1444d84068408a325857420867ff6a1f258029310f811810d6c1e0d09c6bcbb259efa7d94a83e848222359c498209b953bbf57e4fae2c5914a4c1890424ea367424d04d2f37659e8c560158b118c2438f5004947a4d77a0964f04a651ccb355a25))) (wd6 0x9388ce098428106020c54922090e4d240befc3b57a28ac010a4f79c20d02cc579d504c008224b8baf59456008527bce091a0598af3aa09c01048979e780e4c7e5a4094a301898242c21088822aa08550e61324c8441872814852720d36f1fac214082d48c54544484d4408c92d10103840f30383951f9882bbe10140284206bff8bdcb85c8e0b11982ee7e159c97783590005d7fc783ece830d3a3d6f1456008527bce3a0598af3aa425221046971b243f3cbacc6162319c7e1279c7835900626fef212e7c5969e9f9d1677a557ed819a0f91c93c0a414fb61cf89b17826cbcdbe742b63119045474a7a249005f0ac612c6c68630b0706189990cc2f7bcf8c79bb8beaf8bb4d487b0c326822152f473cd14d954ec18e3c7b331ee7c1f9be386f4c1b9e0bc2f1cb92f8c1832e86d69770e3f469b63e83dc3bb2d3a157e9a3ef9e479130150e478749c3ba0a114221005fb7f264e239ee485b5c1384e1785e19925f18172e400002663c7c8946e83abf892347018465d693094e094a61308612390445780b15843022ee9870818040c2924440884e491a440d31ebf11602b2787680484eedc817b7eba020180203051507200ae16612103b671040c0418aa8e7269204abe2f))) (wd6 0x363a0b3c370741020934b9e1e5e6178b0b4ba25ce29404f090049104d275354687024b9616464118b0b4ba25e72809e12009210047e7a235b9ca08126c8fe38bc617a8a6a46a70926ad866c90822efa9aa40ce13f1710b739d2759cf50128db7bd0b62611f5c109bc5610f985d3d4a82a4a4b0b648cbbf4fbd717d96c82ce7c50423e8a231046a29a91acd26ad866c90400838f44a8c3f18b885d8ce9395800b5820894703c1717d0350180e23))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,⟨r6,r7⟩⟩,⟨r8,⟨r9,r10⟩⟩⟩⟩,⟨⟨⟨r11,r12⟩,⟨r13,⟨r14,r15⟩⟩⟩,⟨⟨r16,⟨r17,r18⟩⟩,⟨r19,⟨r20,r21⟩⟩⟩⟩⟩,⟨⟨⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩,⟨⟨r27,⟨r28,r29⟩⟩,⟨r30,⟨r31,r32⟩⟩⟩⟩,⟨⟨⟨r33,r34⟩,⟨r35,⟨r36,r37⟩⟩⟩,⟨⟨r38,⟨r39,r40⟩⟩,⟨r41,⟨r42,r43⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r44,r45⟩,⟨r46,⟨r47,r48⟩⟩⟩,⟨⟨r49,⟨r50,r51⟩⟩,⟨r52,⟨r53,r54⟩⟩⟩⟩,⟨⟨⟨r55,r56⟩,⟨r57,⟨r58,r59⟩⟩⟩,⟨⟨r60,⟨r61,r62⟩⟩,⟨r63,⟨r64,r65⟩⟩⟩⟩⟩,⟨⟨⟨⟨r66,r67⟩,⟨r68,⟨r69,r70⟩⟩⟩,⟨⟨r71,⟨r72,r73⟩⟩,⟨r74,⟨r75,r76⟩⟩⟩⟩,⟨⟨⟨r77,⟨r78,r79⟩⟩,⟨r80,⟨r81,r82⟩⟩⟩,⟨⟨r83,⟨r84,r85⟩⟩,⟨r86,⟨r87,r88⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def wnZ:=tree85 d (rL8 [xrD,xqi,xOm,jeX,xvA,jnx,xFZ,xUR,jbq,xBo,xOj,xDS,xqg,xW2,jvF,jz2,jCN,jeK,xCi] xrD).get (rL8 [(uD),(uKe),((fun t=>jU (t%268435456) (t >>> 28))),(uAA),(uL5),(uAC),(uKw),(uNm),(uB7),(uYK),(uFz),(uUj),(uAU),(uR),(uCt),(uEu),(uBw),(uA),(uGj),(uEA),(uBP),(uQV),(s 3 9 27),(uEt),(uSQ),(uAd),(uCG),(uCB),(uWd),(uQe),(uBk),(uDb),(uGW),(uCT),(uHe),(uKo),(uDm),(uNn),(uZE),(uMj),(uBh),(uCQ),(uR5),(uKh),(s 5 6 4),(uDX),(uUp),(uBV),(uBq),(uFl),(uIf),(uSK),(uCz),(uAV),(s 4 5 4),(uOB),(uAo),(uFg),(uHl),(uBW),(uEY),(uA9),(uAB),(uA4),(uMO),(uPj),(uMH),(uPl),(uU),(uSU),(uZe),(uMK),(uSD),(uJa),(uJW),(uBo),(uF4),(uYn),(uN6),(uAf),(uIi),(uDo),(uBm),(uF2),(uBi),(uAG),(uDC),(uBv),(uCy),(uDl)] (uD)).get (uD) 7 5 7
theorem uClH {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:ℤ}
 (r0:0<=x21)
 (r1:wpb x21 x20 x29)
 (r2:wk6 x21 x20 x29)
 (r3:weu x20 x10)
 (r4:wdV x20 x10)
 (r5:0<=x22)
 (r6:wiO x22 x29 x10 x8)
 (r7:bZx x22 x29 x10 x8)
 (r8:weu x22 x13)
 (r9:wpJ x16 x23)
 (r10:wqA x17 x24)
 (r11:wiO x25 x29 x10 x18)
 (r12:bZx x25 x29 x10 x18)
 (r13:weu x25 x14)
 (r14:wdf x26 x16)
 (r15:wdf x26 x17)
 (r16:wfS x26 x16 x17)
 (r17:woy x3 x4 x15)
 (r18:web x17 x11)
 (r19:web x8 x12)
 (r20:0<=x8)
 (r21:0<=x18)
 (r22:wnY x8 x18 x27 x30)
 (r23:wik x8 x18 x27 x30)
 (r24:weQ x29 x27 x16)
 (r25:wed x29 x27 x16)
 (r26:0<=x20)
 (r27:wdV x20 x29)
 (r28:wdf x19 x21)
 (r29:wgY x30)
 (r30:0<=1+(-1)*x0)
 (r31:who x27 x9 x0)
 (r32:wiS x27 x9 x0)
 (r33:weQ x2 x9 x17)
 (r34:wed x2 x9 x17)
 (r35:ww0 x29 x20 x10 x8 x3)
 (r36:whN x27 x16 x8 x3 x13 x2)
 (r37:0<=x17)
 (r38:wdH x30 x23)
 (r39:wdf x30 x23)
 (r40:wdH x0 x24)
 (r41:wdf x0 x24)
 (r42:zHm x16 x20 x8 x2)
 (r43:0<=x31)
 (r44:wlJ x6 x27 x16 x19 x8 x3)
 (r45:wmP x6 x27 x16 x19 x8 x3)
 (r46:wki x5 x27 x16 x4 x8 x3)
 (r47:wk9 x5 x27 x16 x4 x8 x3)
 (r48:wj1 x7 x27 x16 x31 x8 x3)
 (r49:wfS x5 x7 x6)
 (r50:wfS x6 x5 x7)
 (r51:zB4 x16 x3 x14 x1)
 (r52:zlb x9 x26 x1)
 (r53:wsp x3 x4 x15)
 (r54:wgw x11 x28)
 (r55:xFy x19 x9 x12 x1 x28)
 (r56:bZV x11)
 (r57:wgM x2)
 (r58:bZV x12)
 (r59:wn7 x17 x11)
 (r60:bZV x1)
 (r61:bZV x16)
 (r62:bZa x9)
 (r63:bZa x0)
 (r64:wwj x26)
 (r65:wqL x2)
 (r66:bZa x15)
 (r67:bZa x28)
 (r68:bZa x12)
 (r69:zmD x1)
 (r70:bZa x14)
 (r71:wj2 x9)
 (r72:bZa x3)
 (r73:zMg x16)
 (r74:wn7 x8 x12)
 (r75:bZa x20)
 (r76:bZa x29)
 (r77:(0<=-1+x0+x9+x16+x20+(-1)*x21+(-1)*x29\/0<=(-1)*x0+(-1)*x9+(-1)*x16+(-1)*x20+x21+x29))
 (r78:bZa x13)
 (r79:wv9 x2)
 (r80:wsR x10)
 (r81:zdd x20 x10)
 (r82:wgM x15)
 (r83:bZV x9)
 (r84:bZa x11)
 (r85:wgM x14)
 (r86:wgM x16)
 : False := by
 exact Gap74.uci (jYT x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  (b 43 (b 21 (b 10 (b 5 jVuN (b 7 (b 6 zcZ (l (q jVuO))) (b 8 (l jVjm) (b 9 VUJ (l VZI))))) (b 15 (b 12 (b 11 (l VWg) (l jVuP)) (b 13 (l (o zf5 jVuQ)) (b 14 Fc9 (l (q (jVs~jVc)))))) (b 18 (b 16 (l (q (jVs~jVT))) (b 17 (l jVuR) (l jVjf))) (b 19 (l jVjg) (b 20 xrT woe))))) (b 32 (b 26 (b 23 (b 22 wtP (l jVuS)) (b 24 (l jVuT) (b 25 (l (q (VxO~wjk))) (l (q (VHL~wiR)))))) (b 29 (b 27 ww3 (b 28 (l jVjn) xRt)) (b 30 xpy (b 31 ws5 qSU)))) (b 37 (b 34 (b 33 XiC Fdz) (b 35 Fe9 (b 36 (l jVuU) (l jVuV)))) (b 40 (b 38 wwZ (b 39 (l (q Fep)) (l (q (jVy~jVU))))) (b 41 FYc (b 42 VOX (l VFs))))))) (b 65 (b 54 (b 48 (b 45 (b 44 zjZ (l (q (jVuW~wmg)))) (b 46 (l (q (jVuX~wmY))) (b 47 (l jVuY) (l jVuZ)))) (b 51 (b 49 (l (q (a jVua (v 3)))) (b 50 qxf qxq)) (b 52 (l (q jVjh)) (b 53 (l jVub) (l jVji))))) (b 59 (b 56 (b 55 (l jVjo) (l (q (jVjk~qTJ)))) (b 57 zh3 (b 58 (l FZv) zre))) (b 62 (b 60 jVjl (b 61 xEO zSb)) (b 63 qlC (b 64 zMV (l jVuc)))))) (b 76 (b 70 (b 67 (b 66 jq2 zKs) (b 68 (l Xcx) (b 69 zh9 (l XgO)))) (b 73 (b 71 zIH (b 72 (l Flt) qo0)) (b 74 (l jVud) (b 75 (l FHL) qSO)))) (b 81 (b 78 (b 77 (l (o zsT xMx)) (l (o (q (a (a (a (a (a xih (v 9)) jVc) jVS) jVx) jVw)) (q (jVj~jVC~jVr~jVl~jVW~jVd))))) (b 79 zjV (b 80 (l (o (q FT4) (q VoB))) (l jVue)))) (b 84 (b 82 (l jVuf) (b 83 qhH zzr)) (b 85 zHD (b 86 qj8 qza)))))))
  (d 56 (uD 0x149932) (d 16 (d 10 (d 57 xrD (d 58 xqi (d 2 (wnZ 0xecf07d7c5d3cbe7aecc01e4c406f7e7c0e0fef5008749904842010122200a0eec4f8fd010306838040c2ae7244090df05093524838040c2a7064301111b440c0ce261951d153e6400246edc81213e2097d80ad3e6400246edc81409e2904851908824d14a63c88140be3063af9b015a7cc8843e26f447c481917c6c74940c620e01030ab95c69102817ca320c65f9b885d8ce939f800b3820894703c0bcd1b26fa1112c010228268067970d6f903c2b89961e1cd80ad3e64a46edd49054279828f3602b4f99291bb7204c4f9a10163e4b01b42034471320c8637203f485b9ce9391c52a4231b5af861007ec5df9fc97102cc670fc2679d4202d18f861106f010101232482844040b20a05e31899f3f6f09500091e860a225160e02e89cd80ad3e1e0012376e40a84f013882844040b20703ec830e712cc6b8aeb29804679aa642d5c2606024281282ecc148ac2d62400b726035604024240e82e31ce2598c638aeb29804679aa642d5c26060242a1302ecc14888c2d62400b726035604024260f02ea502b4f9900091b9753e40a81e39) (wnZ 0x4d4b4c2309320c2e8f3e3ba9e77af0fe3faff7cbfa3776262000e97d0141007bdfaf8f8fbc9d07c77be3be2e9e5f3e3ebf1ebe8d76601e7a2037933c3d9828494a8620bce0742311d35effbfe9c05ef9b02b82b81faa4576ecd9932280a53468310bc0fc0fdf70e8c8a108e71ddefbe9b5848e884d47a04694a2a2e974db733bef8fc7ba0c0df331831fef5065c17bedd0799d3a5d17c80d5405eaf9e4fc3f909f974191ae361188a88f9efa812420683412846d61005c200c04909f84e67959be7f12c0051184e0338496783463b20c0a1de1670ba78797ac5e8eb20889795e61928a04c5f891dc54cb9c75e35d1aa081343764cc385382009490540bc23147460c07327076118242c2108882e902c244f279393ed90119008304c86592094893907a5ba1de7ff95611d2f8c9a17c8ca046f1e3a8f5e86b0470c2fc8621be042217507a578d7a0ee178fa7ee2f585fb5c5c5d7e015d3a6f79fa2a47a0a4a74068428240c1206e606065402166c1473034420989f9c0e3a64ad937e1cd08c85454062651f2cd90363f91184117efc32e416c3cc7c594349c74f44f090610a130a417a6fbe19602a1c8f0c83135c190508a10080174c3d216e86bb395636b5e5d65e2a07097806f5b0188f202f041101829381901430660c158f42080871239)))) (wnZ 0xe808251830fde9c20b757a0be3d45c035065732787b809e5413a9e3591af3dbcc2ee319d2725c65c0464b420079eb96fa82853e111a71883b1bdf7d78b23578343818e4d10a114e3cd9e4da63032f5ce6121904d818048643f05cc91f3df5024840d0682508d44620b8401809211315852a3b12514f91f3f7fa602ed04703706e09d646eb274d2d62f8e0085c138175dab0e93f431df7d0e3211118423900f1183918751e5c3c8a0a314281682ef8c83058fb31c508eb166d29b7e0547a9f50a7c889100c424241682f47d318823514d48d7e4a5e824e0800ea6ee48ced381c273f3842dcae13401307a924d2e5e5e2b174541325e6630627ef7a7085bab89a00987a927ad065f2c5b178a82749c6c23125236df7e598c408844b09a01ca946823a29f1fa412a3f381c71cf0c2ef5749b043347b10a71bebd24140b412a1e64a5f047041672bc88008c68429a13ec3f482245d0a30731fc3178c2ef5749b0551ec429c6faf490502d04c87bd1d1e5828efc1a01cb0aef024281845088400b9120418083154ce1a066410b88adc903c83a18d0e020c553866410b88ac1312068ff10e020c552846408105115392064f70a3b)) (d 58 xqi (d 10 (wnZ 0x239320c13e53a9e77be1fc7f5fe3f5fe3a754a860e8bd629a31ef57df07e1fbfe5d078d7be469e5ec3636b71ab71c69c048acc4deae9e1a1b390570b8c42312a234109464a534e54550e172b7d11bc323c1e110d97a8a021a175fa8a809a35059038710e49c79fdd173c61e512f541ee9810010d0470799aa385e5d27a237864783c22272f51404345ebf51501346a0b6075b40a7533b1e03eff7e28e2e5e9e5e8e7f62a364cc1e8a4c4cae1e3ebd25e8387fe20bd6505009484d4107de727a803a8a90fefa3f4b8bc8f5c27ae5d192b3d9178aea9526f7a618a3c71e89c27989c93783f7bdfe1406e44dcf5ddc05e3c7c3cfc1c94c8ec44453c882c85f3838880000fc3c79c4324cfe3ebbe17a7e736fb749200e4c1697afe410f8213e83077ccaf1ba33ebcfdc2f4fc76e92401c4c12202bd7f71c7cfbd05cebc40fefc253fc5fa30ee8c8d04d07a97c33a7272876d28495f83075d1d4a26e28707ee7a64dc5da5ff59c5cbd3cbd1cdcd9c6c8484003c79c00815c3c7dbbd06ee3d33ec7a73dfd7623abe32684fd31694d2242c6a4ad956218e18bf4893e87507adfce072aff4f7ffafd711f2fa72743313d0b611d2929da9a41598f0e7a02120282924ed03948ce8900b992b19c3202b6e250cbcbf0ce77560cd9b4a495b7165cb821a3cc1142e6c17c204f81d41ab5e61f8a7c1f719ce9234f160bae2d700707cc0f90a09845c1734ef83ff3423630225736393640bb3e2627785e9f9d9be1ba490072608282f5fdecf41332fcc31d4032ce7fbe9f12e93c77af07f0fe27c4f8f3f29f8d2ea4a4201d5ca094441778f1f5f1f3ef27423b1e7fbf31713091d0f030f0f1ef075772600145202800333b3307073e32141d30f18351a118952703a7a804b5f97bec5d49234ae045508749bbb37f1a0e8265fe4b1df1bde32d507f02d041381346db7cc39938265dd0a3947bfefee9b053a8894be5f47988bae2e1d9188c6b471b29c7c467cb05a14d68435bcc95e618ea0196710f7cfc9600b440e0e488eac402e2054705092940a017c77efcc2e416c3cc7c55c90b030071e31fd0610a130a8171c3b0b4f0ca1d9808990ad78f005971a0815f0226c0569f300131007b9773e40c2ae51) (d 2 (d 60 xqg (jU 4231694 0x3a76e42f3a3a09310279fa)) (d 60 xqg (d 75 (uPl 0x17b3a76e42f3a3a080f10279fa) (d 76 (uA 0x806f5b) (d 83 (uU 0x94a21044520900928a) (d 35 (wnZ 0xa8c831edc9db90ba26863e1b20787c03e240ec8ff6cb4f6f30bc84a828fe3720bc00fa641047f08c558345f1931ca11a5d3d1b60b9302879008312f5e4d414c6f5ad9696c6411660be80f90760ba640ec5e4fcf21814baa44891f22811710569230c3d01932c3c48375c8b81641bb5e30f877e9e533d8243a2309c065250c7530fc0128a4740a1352e1882e2f0e7e9726cd3034291184e0328f4316a5f004a1c8b40c1352c1982e35b2d2d8c822bd00be80f90760ba640f45e0f) (wnZ 0x25061920c2312a094641442f1cd3f17cfc6c14970ba47f5d2115e9f1c9089b3d0554fce5455630bb59a16e9e3eb5d369865f213e1503f67870b0f5cb3f7efd85e3e342858ca3f5a079e9802804249d05b6399aa404f22292061493785262130818220271122092bf5b40a74429bfc4fdfffa705efad3a99f370a4379b0e4c58ba2f341fc001f83c83a2be3f254ef82fd8c366331a44f8074127c14e8e3f11e1908145f05f91823e341a47011318e2849adc3a4c57e7764075a1924a079b40faf47844c243f5384147d306a0ba7f0e3efff25808a92a09f7c435d53e83dd74282a092571f9cb011525413d7c432e80c5c283dcba126a096af13c60fbf5d956f7098ee3e1f1389c6794fb805520913d8fe39f64a0daa772c8f6306c207314947ceffe2678816b982e17079a317312808c2c909381f3100c0387071099e0f017628ad1d8fce7f7e1da700bd78780de06f0279711bf58285a6228608105e04f96164a0a6a612434382602e265b7dfa6631022112c268072a51a08eef1fa41323ec83105e8c42312a093b54462e54747f77446f0d1e1e110daf514044bafd45409a350594f9e6cf5efb179f1a3d58cbe03a47bd3429261d04b4bdce9f7df54115194a838f140f5f42009711a428261d0574795199f7edc73d588e984e99342687a2b0ad7d4e9020f30ea44a42687507343887cfceec80eb4324940f3681f5e8f088f21fa9c20a3e98350633f873efce5808a92a09ebe2197544d483dcba141504aa7b51f86fcf9f6f9c2f8f87c4e2719e53b701f482440987f1c7d92480d2777318361189504a72783908f36f7c2e406cf112161a43c97226e55070c91c8299bcc8b89a6fe7e080b28238e488902c188798b861a87f905533a543667e7bb100e9a0c489203d901fb4010620fca787f520b65f0e1ffa4b011525413ef886baa4c483dd74282a092576a333c3df9fc97102ec60783cca47b705c20168e1349f2e3bef86580a8723c0e446dd2a0a114201082e59)))))))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,⟨r16,r17⟩⟩,⟨r18,⟨r19,r20⟩⟩⟩⟩⟩,⟨⟨⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩,⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨r30,r31⟩⟩⟩⟩,⟨⟨⟨r32,r33⟩,⟨r34,⟨r35,r36⟩⟩⟩,⟨⟨r37,⟨r38,r39⟩⟩,⟨r40,⟨r41,r42⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r43,r44⟩,⟨r45,⟨r46,r47⟩⟩⟩,⟨⟨r48,⟨r49,r50⟩⟩,⟨r51,⟨r52,r53⟩⟩⟩⟩,⟨⟨⟨r54,r55⟩,⟨r56,⟨r57,r58⟩⟩⟩,⟨⟨r59,⟨r60,r61⟩⟩,⟨r62,⟨r63,r64⟩⟩⟩⟩⟩,⟨⟨⟨⟨r65,r66⟩,⟨r67,⟨r68,r69⟩⟩⟩,⟨⟨r70,⟨r71,r72⟩⟩,⟨r73,⟨r74,r75⟩⟩⟩⟩,⟨⟨⟨r76,r77⟩,⟨r78,⟨r79,r80⟩⟩⟩,⟨⟨r81,⟨r82,r83⟩⟩,⟨r84,⟨r85,r86⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def wiJ:=tree85 d (rL8 [xRz,xIM,jqo,xMZ,xrB,jt8,xPC,xBJ,xS5,xFk,xN4,qpy,xPt,qVy,xGy,jKu,qZG,xKQ,jp5,J8] xRz).get (rL8 [(uD),((fun t=>jU (t%268435456) (t >>> 28))),(uKe),(uAA),(uZR),(uMI),(uJa),(uW),(uMJ),(uR),(uCt),(uGj),(uEu),(uYL),(uIU),(uAC),(uB7),(uDr),(uQV),(s 3 9 27),(uVz),(uMQ),(uHt),(uBP),(uaE),(uHl),(uKs),(uBc),(uGt),(s 5 6 4),(uIv),(uJW),(uDX),(uUp),(uBV),(s 4 5 4),(uAf),(uDm),(uDC),(uDY),(uA9),(uY2),(uEJ),(uGx),(uBq),(uGp),(uCD),(uKr),(uAI),(uG),(uPz),(uHk),(uDo),(uJc),(uKq),(uBr),(uNi),(uGw),(uAV),(uU),(uBk),(uP),(uAB),(uY5),(uIY),(uAG),(uOs),(uER),(uVY),(uDh),(uKi),(uDn),(uDk),(uAw),(uC9),(uDK),(uHe),(uDG),(uBj),(uC6),(uZF)] (uD)).get (uD) 7 5 7
theorem uClI {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:ℤ}
 (r0:0<=x21)
 (r1:wpb x21 x20 x29)
 (r2:wk6 x21 x20 x29)
 (r3:weu x20 x10)
 (r4:wdV x20 x10)
 (r5:0<=x22)
 (r6:wiO x22 x29 x10 x8)
 (r7:bZx x22 x29 x10 x8)
 (r8:weu x22 x13)
 (r9:wdV x22 x13)
 (r10:wpJ x16 x23)
 (r11:wqA x17 x24)
 (r12:0<=x25)
 (r13:wiO x25 x29 x10 x18)
 (r14:bZx x25 x29 x10 x18)
 (r15:weu x25 x14)
 (r16:wdf x26 x16)
 (r17:wdf x26 x17)
 (r18:wfS x26 x16 x17)
 (r19:woy x3 x4 x15)
 (r20:web x17 x11)
 (r21:we7 x8 x12)
 (r22:web x8 x12)
 (r23:0<=x8)
 (r24:0<=x18)
 (r25:wnY x8 x18 x27 x30)
 (r26:wik x8 x18 x27 x30)
 (r27:weQ x29 x27 x16)
 (r28:wed x29 x27 x16)
 (r29:0<=x20)
 (r30:wdV x20 x29)
 (r31:wdf x19 x21)
 (r32:wgY x30)
 (r33:0<=1+(-1)*x0)
 (r34:who x27 x9 x0)
 (r35:wiS x27 x9 x0)
 (r36:weQ x2 x9 x17)
 (r37:wed x2 x9 x17)
 (r38:ww0 x29 x20 x10 x8 x3)
 (r39:whN x27 x16 x8 x3 x13 x2)
 (r40:0<=x17)
 (r41:wdH x30 x23)
 (r42:wdH x0 x24)
 (r43:wdf x0 x24)
 (r44:zHm x16 x20 x8 x2)
 (r45:0<=x31)
 (r46:wlJ x6 x27 x16 x19 x8 x3)
 (r47:wmP x6 x27 x16 x19 x8 x3)
 (r48:wki x5 x27 x16 x4 x8 x3)
 (r49:wk9 x5 x27 x16 x4 x8 x3)
 (r50:wj1 x7 x27 x16 x31 x8 x3)
 (r51:wfS x5 x7 x6)
 (r52:wfS x6 x5 x7)
 (r53:zB4 x16 x3 x14 x1)
 (r54:zlb x9 x26 x1)
 (r55:wsp x3 x4 x15)
 (r56:wgw x11 x28)
 (r57:xFy x19 x9 x12 x1 x28)
 (r58:bZV x11)
 (r59:wgM x2)
 (r60:bZa x14)
 (r61:bZV x12)
 (r62:bZV x1)
 (r63:bZa x4)
 (r64:wn7 x17 x11)
 (r65:bZV x16)
 (r66:bZa x9)
 (r67:wwj x26)
 (r68:wqL x2)
 (r69:bZa x15)
 (r70:zmD x1)
 (r71:wj2 x9)
 (r72:zMg x16)
 (r73:qjE x9 x16 x20)
 (r74:bZa x13)
 (r75:wv9 x2)
 (r76:wsR x10)
 (r77:wj2 x14)
 (r78:wgM x15)
 (r79:wv9 x7)
 (r80:bZV x9)
 (r81:zdd x20 x10)
 (r82:wv9 x10)
 (r83:bZa x0)
 (r84:wqL x16)
 (r85:bZa x11)
 : False := by
 exact Gap74.uci (jYT x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  (b 43 (b 21 (b 10 (b 5 jVuN (b 7 (b 6 zcZ (l (q jVuO))) (b 8 (l jVjm) (b 9 VUJ (l (q (jVb~whA))))))) (b 15 (b 12 (b 11 (l VZI) (l VWg)) (b 13 wvA (b 14 (l jVuP) (l (o zf5 jVuQ))))) (b 18 (b 16 Fc9 (b 17 (l (q (jVs~jVc))) (l (q (jVs~jVT))))) (b 19 (l jVuR) (b 20 (l jVjf) (l jVjg)))))) (b 32 (b 26 (b 23 (b 22 xIk xrT) (b 24 woe (b 25 wtP (l jVuS)))) (b 29 (b 27 (l jVuT) (b 28 (l (q (VxO~wjk))) (l (q (VHL~wiR))))) (b 30 ww3 (b 31 (l jVjn) xRt)))) (b 37 (b 34 (b 33 xpy ws5) (b 35 qSU (b 36 XiC Fdz))) (b 40 (b 38 Fe9 (b 39 (l jVuU) (l jVuV))) (b 41 wwZ (b 42 (l (q Fep)) FYc)))))) (b 64 (b 53 (b 48 (b 45 (b 44 VOX (l VFs)) (b 46 zjZ (b 47 (l (q (jVuW~wmg))) (l (q (jVuX~wmY)))))) (b 50 (b 49 (l jVuY) (l jVuZ)) (b 51 (l (q (a jVua (v 3)))) (b 52 qxf qxq)))) (b 58 (b 55 (b 54 (l (q jVjh)) (l jVub)) (b 56 (l jVji) (b 57 (l jVjo) (l (q (jVjk~qTJ)))))) (b 61 (b 59 zh3 (b 60 (l FZv) zIH)) (b 62 zre (b 63 xEO (l jVi9)))))) (b 75 (b 69 (b 66 (b 65 jVjl zSb) (b 67 qlC (b 68 (l jVuc) jq2))) (b 72 (b 70 zKs (b 71 (l XgO) (l Flt))) (b 73 (l jVud) (b 74 (l (o (q (zwj~jVr~jVS)) (q (VTm~jVl)))) zjV)))) (b 80 (b 77 (b 76 (l (o (q FT4) (q VoB))) (l jVue)) (b 78 xQ8 (b 79 qhH (l (o (q (a (k 4) jVF)) (q (a wpB (v 7)))))))) (b 83 (b 81 zzr (b 82 (l jVuf) (l (o (q VPR) (q VXX))))) (b 84 zMV (b 85 (l VNc) zHD)))))))
  (d 58 (uD 0x1459b4) (d 11 (d 2 (wiJ 0x1d85249e9f0f8faba797cb5d9803c98815f1cf81c19c906c5a1601030ab10c547910283f8512f038f4f9c38750ba78c6209cee42561e8640d8ee483487815a5cc8843e1eabd14a6c481a1bc2917a7c7c7d5d3cbe5aecc9e0047ef4e39f3e07867681e3c5a72f3c7af8ebdf5a143102097ef38eb05012120ac0f66241afcceae216e70fc25f9d420b4ef960d0bf0105048749104842010126240a0af090d0108858040c2ac78440909f111518fab98bbe3cf2f96ba949e0008fdee7e7c1088f25168640c2ac4310c30cd0440b07e26305c7e172793e6878bcce7e5d4a4780023ebe38f8270de3a4112f979892c0149ab9cc8140be4a1ef979892c0149ab8dac8150bc4e30fcbeb13ce8e95000b982a13e6f7106850049e35eb820854503207c04ea0a110102e01c0fda1e0ad2e640024ee6d51902c0bf8f169cbcf1e3c7c75efad0a188104bf79c7582809098580785023b) (d 61 xIM (d 18 (wiJ 0xed250b4190182962008150c183320840d9bed098f039deb8a88a591a28888a8c428be8a3a3a1481e99f1a5c989ce4a141a1ae472f5e2f11a5c8f2f11a8e22a33682361850c4d934a3c7482e33cac13e0e4533260a3c0fff233eb08e97c64d0a708517a5eea4fa02aac51c314e23ace33be17337507a4b9ffebe2fd711f2fa727434e2b6ae6e76245be894a8f0e23c8fa26262ba0ed07a63c7074a3732ec7f1ec2ef774214a28b48a792ebf3a62742d0525fa1944a86d7e3cd07c8545406260f91967c81b19caa9f7c273e407698f1e0730730535c8e73d9b0c052963c190760a6096076b874e645049090e09407c3bf7076302a0462c6c2cec153e04c4c8464d4c8e282a7920605bbc118a664c3a549e7d0a049081a0d04a11a9c2005c2014049091c272bd0efdc1d85840a8118b1b0b3b0527c0989920c8fc8e9c2c29c9d899dc905088527481213e1131e0722839990760648c1216108444164816122793c9c9f6c809480418264334904a449c83d27ccb31ffe443d611d2f8c9a16c8ca046f1e3a8f5e86b1470c2fc8621de04221750784b997dfa1b631044218208f202f8612a8fe5fae3a764a0a48f2314cc74c8c3ef9fa29462044a68a1f422f86267b9830c94805007959b07d83090dc030870241) (wiJ 0x3b340e13ed3a9e77be1fc7f5fe3f5fdfa754a860e8bd629a32ef57df07e1fcfe5d078ebb5a4b31ae2b7da617080556b08637818090a04807bc0a0e452c3326444a4b545055074e3527c365fb3f9cfbe0bc302e1833604b103376932000d8af440981e1ca0d20edcf4be7dbcee0b478e2140f65200df21328641038ec5ee32978fc65786168e6262904e0980a404058b2a0104656223f2323e05d85883f6fe6118dc7e2f9f46cc970ba493d74843cde4f8e1e86e0e82b6de7a82717ee04740b759d271740d2f87a26916607b74e8266be8a929980a2bf3c7d482c4e11e80bc812d0a524969c21f170882c69e12a07d7f3f1533c0b8c30c33c12989c01406144b91e9053c1482f67ddf99f8f478c88230845980650881b65e02a2a8410884a4d9900c63e4084f0c1500a61c403caf95d0c408a1065d0f081853e0d1f7a6df0bd3e8f491705c93e5c90410dc39a523c82b5fcba15bf31b63c8a5a65a27c8c5d8f23caa18ede968295dcc031f9f89b34059cb1c915501b735858c07ffc8275bd897e77f9b3691e7172f4f05f1e8e0bedfc6c8484303d3cb0b088dc3c7dfbd078b3cc4e0fcf6f9af15588f2f4c9a1368c5a234891d494fe1f1c31fc389a242875074af8fb0d67c14c2e13c11e403f4514820a5c7c1eba7045e905aab94647e3f0c438c18f4840821030a7cd12dfbfbd1cd758c2b6cda52cf022133d83054e4400e54775cb18f1d8767817e2a7084a3aa7eff3956d829d643a6f37a5cfc8353021d188c731e410d364a72f19a0c063c32e09cd08e9fa9cfe704be0bf730582c7e3f19914fe303663a391c20191e9840ac5f25f99833e140a9c22ca125373c4822a75c0f48422902218eb1a805d220852f2fbfc104d60b9411451f424e4d7090f63cba4da18689b2420c127231a43402a3f14b0cc99281c292d3025b9bc962ea491a53022a843a4fdd9cf8d07412a2f258f9b83196a83d8168209c09a56dce61cc9c12a1e84bbfefee254d829d444a5f2fa3cc44d7170ec8c4635a38f94e3e234e582d0a6b42120fffa8b011525437886baa4c3d07bae7a85054121fe956a91fe7fc78b2e05f78f03f07e79723f3f64488417428110bcf4f0c8f7e6192b018ef3f7d861922865863d829d9305c1002a79e4eaf098e70255)))) (wiJ 0x7aa004781c68152e82631046a29a91a8683d91b0c9c904008e878a586624144ca89a12dfbfbd1cd758c2b6cda52ce41044267b03d4e4400e54775cb18f1d8774002fc54e1127f88aa949c6bd8e64cdf8726e01d140870a74110500549236ac983279124184ee4191698e34060a1ac0703102082508452211c2201084220885041a4de585e53f044e091d3409c023401061b97bfc4124cef6e8eace5d5946d04c2e941cf293276eddb233c13cbf8fb8fc7f430b4731314822002d4c05201ec534d05232b111f313400d2e92c41f4af291614b08b0081853604d8a04e20484444882093ddb015a701790f20f90f7a2825c481c91e4f573f7e23de0bf7c7c19c33932f267166ee4c83ca48684c4be4c7bc3d39ca4a4080b3b3120726189b710b74ef25840130f524f4aef922690051504f1fcd4c22edc42dd3bc961004c3d493d683df2c5d200a2a0a2379b25111008046201c0cc108bc5f7d098d1904543a51e88747a368fd1e7151ac321902b89c8b40d2f19b885d8ce939d800b9820894703c07c5332c264a0742121fca4d789eb11d309d326848134e2b15afa91a74a3861d3c89487506d0fc1149024a301846091304422208920c8704898ce4543d4804e622814852720ee174af4922b94ca4240e2b37dfaa31045a89281bd35cc175d80554c0f22f577e8a4da0c5571facb011525413d3c432e80c5c483dcfa126a0960f940e8295e8f9befc49600b4cd109d07cfc7cf8dcd0410392272cba3208a5a740977407c8275cd83699044ffb9195bf3f8c97102ec60783cca47b305c2003f4f098377cf906580a8390f01c3c240a1170508a910880f7c514042c020783c22041f724314eb6ad2025ef116020c552746408105319412065e79221d044520900968b049df0a57)))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,⟨r16,r17⟩⟩,⟨r18,⟨r19,r20⟩⟩⟩⟩⟩,⟨⟨⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩,⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨r30,r31⟩⟩⟩⟩,⟨⟨⟨r32,r33⟩,⟨r34,⟨r35,r36⟩⟩⟩,⟨⟨r37,⟨r38,r39⟩⟩,⟨r40,⟨r41,r42⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r43,r44⟩,⟨r45,⟨r46,r47⟩⟩⟩,⟨⟨r48,r49⟩,⟨r50,⟨r51,r52⟩⟩⟩⟩,⟨⟨⟨r53,r54⟩,⟨r55,⟨r56,r57⟩⟩⟩,⟨⟨r58,⟨r59,r60⟩⟩,⟨r61,⟨r62,r63⟩⟩⟩⟩⟩,⟨⟨⟨⟨r64,r65⟩,⟨r66,⟨r67,r68⟩⟩⟩,⟨⟨r69,⟨r70,r71⟩⟩,⟨r72,⟨r73,r74⟩⟩⟩⟩,⟨⟨⟨r75,r76⟩,⟨r77,⟨r78,r79⟩⟩⟩,⟨⟨r80,⟨r81,r82⟩⟩,⟨r83,⟨r84,r85⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def wo0:=tree85 d (rL8 [J9,JAC,JAD,JAE,JAB,JAF,JAG,JAH,JAI,JAJ,JAK,JAA,JAL,JAM] J9).get (rL8 [(uD),((fun t=>jU (t%268435456) (t >>> 28))),(uCt),(uAA),(s 3 8 18),(uAF),(uYW),(uR),(uPi),(s 4 8 9),(uZO),(uZF),(uSO),(uIl),(uI),(uHe),(uHU),(uNo),(uYf),(uN6),(uGu),(uEJ),(uC1),(uFy),(uGj),(uC7),(uA),(uIa),(uCq),(uaz),(uMO),(uBc),(uYX),(uW),(uMJ),(uIU),(uNm),(uVh),(uIV),(s 4 7 20),(uGW),(uSD),(uP),(uWm),(uP6),(uIj),(uCk),(uZe),(uK9),(uNn),(uZG),(uKj)] (uD)).get (uD) 7 4 6
theorem uClJ {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ℤ}
 (r0:0<=x20)
 (r1:wk6 x20 x19 x25)
 (r2:weu x19 x10)
 (r3:wdV x19 x10)
 (r4:0<=x21)
 (r5:wiO x21 x25 x10 x8)
 (r6:bZx x21 x25 x10 x8)
 (r7:weu x21 x13)
 (r8:wdf x22 x15)
 (r9:wfS x22 x15 x16)
 (r10:woy x3 x4 x14)
 (r11:web x16 x11)
 (r12:we7 x8 x12)
 (r13:web x8 x12)
 (r14:0<=x8)
 (r15:0<=1+x17)
 (r16:wik x8 x17 x23 x26)
 (r17:weQ x25 x23 x15)
 (r18:wed x25 x23 x15)
 (r19:0<=x19)
 (r20:wdV x19 x25)
 (r21:wyB x18 x20)
 (r22:wgY x26)
 (r23:0<=1+(-1)*x0)
 (r24:wiS x23 x9 x0)
 (r25:weQ x2 x9 x16)
 (r26:wed x2 x9 x16)
 (r27:zkw x25 x19 x10 x8 x3)
 (r28:whN x23 x15 x8 x3 x13 x2)
 (r29:0<=x16)
 (r30:zeS x15 x19 x8 x2)
 (r31:0<=x27)
 (r32:wlJ x6 x23 x15 x18 x8 x3)
 (r33:wmP x6 x23 x15 x18 x8 x3)
 (r34:wki x5 x23 x15 x4 x8 x3)
 (r35:wk9 x5 x23 x15 x4 x8 x3)
 (r36:wj1 x7 x23 x15 x27 x8 x3)
 (r37:zbh x7 x23 x15 x27 x8 x3)
 (r38:wfS x5 x7 x6)
 (r39:wfS x6 x5 x7)
 (r40:zlb x9 x22 x1)
 (r41:wsp x3 x4 x14)
 (r42:wgw x11 x24)
 (r43:0<=-4+x18+(-2)*x9+(-2)*x12+(-2)*x1+(-3)*x24)
 (r44:bZV x11)
 (r45:bZV x12)
 (r46:zmD x13)
 (r47:bZa x14)
 (r48:xau x7)
 (r49:bZV x1)
 (r50:(0<=-16+(-1)*x5\/0<=15+x5))
 (r51:bZV x15)
 (r52:bZa x2)
 (r53:bZa x9)
 (r54:zh1 x3)
 (r55:Xmd x6)
 (r56:wwj x22)
 (r57:wgM x14)
 (r58:zmD x1)
 (r59:zmD x15)
 (r60:zh1 x2)
 (r61:wj2 x9)
 (r62:xIu x22)
 (r63:wn7 x16 x11)
 (r64:FwO x9 x15)
 (r65:bZa x0)
 (r66:bZa x10)
 (r67:zdd x19 x10)
 (r68:zmD x3)
 (r69:bZV x23)
 (r70:bZV x9)
 (r71:wj2 x2)
 (r72:wgM x8)
 (r73:zMg x4)
 (r74:bZV x14)
 (r75:wgM x10)
 (r76:wqL x2)
 (r77:wgM x16)
 (r78:bZa x13)
 (r79:bZa x12)
 (r80:wgM x15)
 : False := by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
  (efAT ww3 (l jVug) FbN FCY zfR (l (q jVuh)) (l (o zpZ (q jVui))) (l jVjp) (l (q (jVb~jVM))) (l jVuj) Fa0 (l (q (qvb~wgh))) xIk xrT woe xPN (l jVuk) (l jVul) (l jVum) wss (l (q (jVi~zco))) VLG xLl ws5 (l jVjq) VTe XiG (l (o jVun (q jVuo))) (l (q (a jVup (v 2)))) zec (l VF6) zfE (l jVuq) (l jVur) (l jVus) (l jVut) (l jVuu) (l (q (jVF~jVU~jVM~jVX~jVA~jVP))) qxf qxq (l jVuv) Fe7 FDY (l (q jVuw)) zh3 zre (l (o (q (wh7~jVk)) (q (a (k 2) jVL)))) zIH (l (o (q (zeH~jVF)) (q (a (k 6) (v 7))))) xEO (l (o (q (zS0~jVE)) (q (a zzw (v 5))))) zHa qAx qlC jVjr (l (o (q (qez~jVQ)) (q (a (k 17) (v 6))))) (l Xbo) qj8 (l XgO) (l jVjs) (l jVux) (l Flt) (l (o (q (wrF~jVb)) (q (a (k 7) jVO)))) (l jVuy) (l (o (q (a (v 9) jVM)) (q (zwj~jVo)))) zMV zRY (l (o (q (qdS~wgg)) (q (jVh~wfP)))) (l jVib) xRG zzr (l VNL) (l VPW) (l (o (q (wmT~jVY)) (q xWg))) zl5 xIz jq2 qza zjV zh9 qhH)
  (d 9 (d 44 (uD 0x1398ab) (d 39 (d 45 J9 (d 46 (wo0 0x28044d9a3d04b0bbcbe8429411621449a2baf9f64222f9abc98c02b11e1b78fc5802b3279407bc9a2224909624a07fc82848cc0540f7e14938e75d16b9cb90700a1830408a8d0701ec9998fdb8f98f9a88a009f83e60c15d9905213c80884040a2241227b43536371112751602b1f4336040146f38324770828740c020615233210487ee4e9d3ab3972171e260024673f20b8ddda01228f20108402024424140bbc0af4f8fc28b83debc7c442802472608215140c83d01912010440202481017978c04cb044244c08a22a26483e982885090460f202423c020614324263031202828542387210904f033480844040a40707e012b0340100842010148140b8fcd05821a3c799f6a2009000f9bc183084ca04a0ff91e2164c528251a38861105ca3c67f8305109960a01e31) (wo0 0x140226cbcf018994bfef97017be2c0ae8ae07ea915eb366448a0200a9a141105e07e07ea854444849008e88a0f4c94ffad27172f0b02ba2b9f2522bcb2b29090a0103252a0a20371f1f25054c243d77c2260652792d9bf1d50cc4b90fd009882849070360f0cd9d7fa13ece03bd09f3f03be8ef82bebe477efcf671188f00e973e0f03883bc15f04fd7c3e8f2390b3121d1581e3677faf27172f0f03fa3f82fa723fcf2b2909102f010005702f9f2707361db9d50c2e1bee3082c461134026944c0186f27a048021099bf0508fd0d192125390cf0e2e917e7bcc5c3e513445c041a22f9e01828c5478520f867a4d019aecc46020c7c2fc3c2e416ccc4e26406911e9830854884e0f8e6a62578abf0e416405382734c2459c8ec813105091960a01e99292c2b46949fbf6e05e2c3c2d2c152c6c642444384de389793f2a0a8221b33e61c16365ad5bd3975edd6a44a710a4ddd99732741404a442b07cd16aef942dcff194471b5af2e14834c7134f2f71b7391859390a0a03797c204976580879383c210501a960d41f8be732fba6a3a29241ec0231fa18a0a0210afef92882893a7605c50e152824a35004123189727ca048042e5b926852d5d4ec2ef145352355349810a29b2bafa82260858af74e38eb800d332c11535ee6c445d1ba6193141004a4c2a07af2eae1df7960b947144e84274d34514004a3450f2e9f504260866a7881439f86f87c5e61753944d1170106889f3c030618a910b01f1518d52c2b7bfb860b8c70c4d8226cb34524625c9b3c9f4821e8121727fe84973e710593afc6908d2272f202441f4bc73b2125292c2ce0b7ee1059c34c123e1942b89bf440fa3f08886289e0080c1491004c43839041d43bf18669fa8f89720b6664e24e5c5c41a38f1a26830850a85c0f6708215b54e82ce5f59910c5711597982444223fc036202b81077bc29a787be7c5c17850f0545024b1b3b04091e1b0b35e5f95054410d8deb03ff7d0e205880e2902468088b267901021199d58c77d2cac247484c89c04e651870f572723b3a0131d05092970c81e68a57))) (wo0 0x5a80440a1270308ebfd4fcb85ef8b5694dab36644820295a408725ebf578be32241884a683b07c3151910a687a72f8bc61778aaa4693804a237cf820a325221483e58544ece72169caa1a998902a927275e6c042283cf20d9513c01018292200aa0a6120836ff38b1f52a1faa6e17be152a22aacd89a093c27657afcfa106212950d41f00d880ae041dca468936e5a65103aa65552355343e8219a68a1ebb39f242e7bab68217))) (wo0 0x1008ac272d4e061e455e3b885b8d693ace5087811343dea14078439f7e0294d75c60baf1f961778eba6784796d000ca0670c2efac3443c2bcb9edf4bc5c42dc6b49c5dce37058f44deac5d0784d8f84cdf4b45c42dc6b49d670f85e1103de9c1044a48270782b404fd387818bc986c9fedfd234bc8f57deba654e629da2840dc7b08223ac79c5fa4e13c269ba1de1fa3f13c60bbc9ca619a284189a080133e5c96425bfc7e085020b5031535112135102324b44040e10cc0e0e547e220ae840500a0841408e8880f13efbfbe932d901d282652742274d38610154c106269de3a6490ceef0994d6881401357845e3c4c3629fb7ec9b11d5e9a3421f4c5a534810b1a10a56c59631c317cfe90d6df68e59990452d3aa19c61109a1175cb86210d9c7deebf41278bcbe1f04ba4b9593c92e165f3b90c061c1314381c271bc563f1f140a044af994d68814013575d1fef8e3602a49304c38604b92cf0f10508a1509c1e760f1e360159f80003c0002672f220ed3cf0d98a3270311cb6d268506172cf227278502222841ea3c31cb6d2a830b9230106320808a120451e74211cfcccbb0bc7e585de4f83db571730602230c2ef9f641464a4c2f07882ee75c0aae786c740003c0043eef883f37486b3e03551a7b1c4c2f40002101e8081180f8e5c4c10b25e6c1830b8f942dc9de2cc2313407237a850521049c82cf814c9ee144014006837202041c8fa6231cb608a5a75ca5d003208d72e9883f173c7ec58895c6b9c1f4c41100bde7040920c0681f24818040c293010e570e420b43c11398ab0180e49))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,r16⟩,⟨r17,⟨r18,r19⟩⟩⟩⟩⟩,⟨⟨⟨⟨r20,r21⟩,⟨r22,⟨r23,r24⟩⟩⟩,⟨⟨r25,r26⟩,⟨r27,⟨r28,r29⟩⟩⟩⟩,⟨⟨⟨r30,r31⟩,⟨r32,⟨r33,r34⟩⟩⟩,⟨⟨r35,r36⟩,⟨r37,⟨r38,r39⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r40,r41⟩,⟨r42,⟨r43,r44⟩⟩⟩,⟨⟨r45,r46⟩,⟨r47,⟨r48,r49⟩⟩⟩⟩,⟨⟨⟨r50,r51⟩,⟨r52,⟨r53,r54⟩⟩⟩,⟨⟨r55,r56⟩,⟨r57,⟨r58,r59⟩⟩⟩⟩⟩,⟨⟨⟨⟨r60,r61⟩,⟨r62,⟨r63,r64⟩⟩⟩,⟨⟨r65,r66⟩,⟨r67,⟨r68,r69⟩⟩⟩⟩,⟨⟨⟨r70,r71⟩,⟨r72,⟨r73,r74⟩⟩⟩,⟨⟨r75,⟨r76,r77⟩⟩,⟨r78,⟨r79,r80⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def wqe:=tree85 d (fun i=>[JAN,JAO,JAP,JAQ,JAR,JAS,JAT].getD i JAN) (rL8 [(uD),(uAG),(uCD),(uCt),(uAB),((fun t=>jU (t%268435456) (t >>> 28))),(uKB),(uAC),(uIC),(s 4 8 9),(uAj),(uFx),(uOx),(uSr),(uBW),(uBH),(uDh),(uI),(uHm),(uSV),(uI4),(uJg),(uAm),(uDn),(uKq),(uL8),(uDa),(uZE),(uHR),(uBm),(uGt),(uIf),(uEL),(uAV),(uP),(uC8),(uDQ),(uBg),(uQe),(uMK)] (uD)).get (uD) 7 3 6
theorem uClK {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ℤ}
 (r0:0<=x20)
 (r1:wpb x20 x19 x25)
 (r2:wk6 x20 x19 x25)
 (r3:weu x19 x10)
 (r4:wdV x19 x10)
 (r5:0<=x21)
 (r6:wiO x21 x25 x10 x8)
 (r7:bZx x21 x25 x10 x8)
 (r8:weu x21 x13)
 (r9:wdV x21 x13)
 (r10:wdf x22 x15)
 (r11:wdf x22 x16)
 (r12:wfS x22 x15 x16)
 (r13:woy x3 x4 x14)
 (r14:web x16 x11)
 (r15:web x8 x12)
 (r16:0<=x8)
 (r17:0<=1+x17)
 (r18:wnY x8 x17 x23 x26)
 (r19:wik x8 x17 x23 x26)
 (r20:weQ x25 x23 x15)
 (r21:wed x25 x23 x15)
 (r22:0<=x19)
 (r23:wdV x19 x25)
 (r24:wyB x18 x20)
 (r25:wgY x26)
 (r26:0<=1+(-1)*x0)
 (r27:wiS x23 x9 x0)
 (r28:weQ x2 x9 x16)
 (r29:wed x2 x9 x16)
 (r30:zkw x25 x19 x10 x8 x3)
 (r31:whN x23 x15 x8 x3 x13 x2)
 (r32:0<=x16)
 (r33:zeS x15 x19 x8 x2)
 (r34:0<=x27)
 (r35:wlJ x6 x23 x15 x18 x8 x3)
 (r36:wmP x6 x23 x15 x18 x8 x3)
 (r37:wki x5 x23 x15 x4 x8 x3)
 (r38:wk9 x5 x23 x15 x4 x8 x3)
 (r39:wj1 x7 x23 x15 x27 x8 x3)
 (r40:wfS x5 x7 x6)
 (r41:wfS x6 x5 x7)
 (r42:zlb x9 x22 x1)
 (r43:wsp x3 x4 x14)
 (r44:wgw x11 x24)
 (r45:0<=-4+x18+(-2)*x9+(-2)*x12+(-2)*x1+(-3)*x24)
 (r46:bZV x11)
 (r47:bZV x12)
 (r48:wn7 x16 x11)
 (r49:bZa x13)
 (r50:bZa x14)
 (r51:bZV x1)
 (r52:bZV x15)
 (r53:bZa x2)
 (r54:wwj x22)
 (r55:wgM x9)
 (r56:zmD x15)
 (r57:zMg x1)
 (r58:zMg x22)
 (r59:wqL x2)
 (r60:(0<=-1+(-1)*x9+x15+x19+(-1)*x20+x23+(-1)*x25\/0<=x9+(-1)*x15+(-1)*x19+x20+(-1)*x23+x25))
 (r61:bZa x0)
 (r62:bZa x10)
 (r63:wn7 x8 x12)
 (r64:bZV x23)
 (r65:wgM x2)
 (r66:bZV x9)
 (r67:bZa x25)
 (r68:bZa x12)
 (r69:wwj x3)
 : False := by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
  (efAI ww3 (l (q (Xad~jVv))) (l jVug) FbN FCY zfR (l (q jVuh)) (l (o zpZ (q jVui))) (l jVjp) (l (q (jVx~whA))) (l (q (jVb~jVM))) (l (q (jVb~jVc))) (l jVuj) Fa0 (l (q (qvb~wgh))) xrT woe xPN (l (q (VIH~wk7~jVs))) (l jVuk) (l jVul) (l jVum) wss (l (q (jVi~zco))) VLG xLl ws5 (l jVjq) VTe XiG (l (o jVun (q jVuo))) (l (q (a jVup (v 2)))) zec (l VF6) zfE (l jVuq) (l jVur) (l jVus) (l jVut) (l jVuu) qxf qxq (l jVuv) Fe7 FDY (l (q jVuw)) zh3 zre (l jVuy) zjV zIH xEO zHa qAx (l Xbo) (l (o (q zHO) (q qyA))) (l jVjs) (l jVuz) (l (o (q Xmo) (q VVF))) jq2 (l (o (q (zwj~jVM~jVh~jVl~jVU~jV9)) (q (a (a (a (a (a (v 9) jVo) jVi) jVS) jVR) jVv)))) zMV zRY (l FHL) xRG (l FZv) zzr jmU zh9 (l jViZ))
  (d 12 (d 46 (uD 0x1358ae) (d 41 (wqe 0x5e6078043c620e26e3085bab401308a929a5cbcf58ba2a0816ed64501f88d93623abd326847a328237871d0857abb08e18bf3ea0bd5eff8b2d27172f0b02b82b9f2522bcb2b29090a0103252a2a20171f1f4e141da9de9f1fa020a121a20b8ef8aac247442621e804d294445c1eae5d199d3e82a4fb0561df287b05ca38a1f4213a69821009365e82e9f4e105a9784a653430211f02c880b40423c4017a062240100e810439017d54a8588167f18abdf8d70c1718e18f6093659a292312edf27e340a0acef5235be24b2b091d10988f404d2946c1eaeba333cfa0a41f149411e0f038ebe3c5f6e23d5fad1c884772326e3862e3bf3e222907e81ca484c3517b5f1c53623abeb464046e0c3612b157857cf8104fd0546f8e61824030489b980c11812994402803a67620e762c056ee24424e3dcf8a1205cbed64503cfcca05808a73a49a909888f1a52812078aecdc5739d2e1907009173a30a061151e0e8bda101213880884040a2301227b536301898080a03030c60a81428028141514941048476e70808740c02061512b89220507ee438e89d745c320e014b0a081151a0d8bdd10274e40888105130101bbb3c24acd9bc7c442802473208215140c0be02690108808122301013c024e06802010840202a8281f1bd409011270c30fc6c820004c1002c3048c20942e3e23384162308f404d2984410816ba8f9c41183c249) (wqe 0x3c2f023e4331070b9dd3b0b4e4d0d4c942a4b4d2ad994d1b49048cf6bf4042440ca86a7cc2e9e25415252585b02d44ba32fa7904c9f638a8743d85de29a91aa9a482402552f42ebe9c20a18f02c880b40423c80beaa542c40b3fa4f9be9108ab33a4eb39c60004bd089ede71048bf84a653430211f5484a17))) (wqe 0x17179e18148118a29a99e637105b8ce938de310bc61079ecc209f873fcfd95f6e23d5f26669266a9da74a0a381a94de1e0018f6fc7b78df6cb50793768888980562686a64025e64d6d58352fc9e023e32282142310757efc4ea9b11d5e9934254c229a7a3c49c08e18be7c894875063276adfbf94eb4dc47abe9c9d0c7d38b6539f41b09296d0d0c0478717f3ed0731f22fffab958476e464682688214d4b12c906822089192470617e76a0da3e4331a215404c5d08391fe114105d41952a44c2752063325b1020e21cc1cce6a3e442bf081501a1420a2474441794f3e998b2e1478f1248f832a747a801e014a93162478f2044c90690f424402011880662d0410e1d5efdc61388166318fc24f394221e98c01e5dca13e14c1cf98e8d80a92784c71815c749e63983c142265826178bde5e9c6338452d0e021e443040f4e972e5d27030c94905c2fc822138e278c177a3298668a1064d1400f3ef92d046ff5e58a71411b68cd3ab16102a1285020f2f7ccaa07212130b85f90442663c0e3abf1f2fabe35e7df586083e41e4927ebe9d34227e0a9eea4275f717b4535234534c6904310328b2cf4bbd049c40a32332188bd89a4acbd8bab8e2b217400461314a7579f4103be7afde2fb68d1ca23a60c08f083c489f4bdf23e82737b468e3471c17c2dc62214c6271e7d03089078482f3c0e2ef744d24754e39c346c346d324299e39cf3436195606012130c85e37c4442b1d902842a20a4232b95679049a40802428150bd0b6020480c14440382e5200c6110738d082273a1333f5e53c5f5d1eba4100735020c67d03adf5c6b8c1f4c411089df3040920c0685e988301062a20472302449a40bb5ca11358ae0180e45))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩⟩,⟨⟨⟨r26,r27⟩,⟨r28,r29⟩⟩,⟨⟨r30,r31⟩,⟨r32,⟨r33,r34⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r35,r36⟩,⟨r37,r38⟩⟩,⟨⟨r39,r40⟩,⟨r41,r42⟩⟩⟩,⟨⟨⟨r43,r44⟩,⟨r45,r46⟩⟩,⟨⟨r47,r48⟩,⟨r49,⟨r50,r51⟩⟩⟩⟩⟩,⟨⟨⟨⟨r52,r53⟩,⟨r54,r55⟩⟩,⟨⟨r56,r57⟩,⟨r58,⟨r59,r60⟩⟩⟩⟩,⟨⟨⟨r61,r62⟩,⟨r63,r64⟩⟩,⟨⟨r65,r66⟩,⟨r67,⟨r68,r69⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBcS {zF zH zP zQ zR zT zU zY zZz za zb zd ze zg zg1 zh zi zl zm zo zsec zth zy zyy:ℤ} (st:uev ze zi zb zH)
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:zmo za zh zo zy)
 (r8:wsP zth zo zg)
 (r9:(zm>=0))
 (r10:zoz zm zth)
 (r12:zvc zl zm zth zi)
 (r14:(zy<=1))
 (r16:(zF<=1))
 (r18:zmx zo zd zF)
 (r19:wsP zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))
 (r22:zrv zo zg za zR zth zm zQ)
 (r29:(zg1>=0))
 (r30:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))
 (r41:((zg>0)->(((zm+zi)-ze)<=(za+(2*zQ)))))
 (r42:(zyy>=0))
 (r45:zBK zY zo zg zl za zR)
 (r46:ztz zU zo zg zT za zR)
 (r47:zuJ zZz zo zg zyy za zR)
 (r49:zqB zU zZz zY)
 (r58:qlA zg zi zR zth zm zh zP)
 (r59:qDH zd zg zg1 zP)
 (r62:(((zR-zT)%8)=0))
 (r65:((zg1-(zg1%2))<=zsec))
 :0<=(((((((0+((-1)*zl))+(1*za))+(2*zd))+((-1)*(za%2)))+(3*zi))+(2*zP))+(3*zsec)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let zmx0:ℤ:=(max (0) (2*zm-zth))
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (zth-zdq1-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx6:ℤ:=(max (0) (zth-zdq1-zh-0))
  let zdq7:ℤ:=((1+zmx6)/2)
  let zmx8:ℤ:=(min (zg) (zg1))
  let zdq9:ℤ:=((zR-zT)/8)
  let zdq10:ℤ:=((zg1)/2)
  let zdq11:ℤ:=((za)/2)
  exact uClG (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq1) (x11:=zdq10) (x12:=zdq11) (x13:=zdq3) (x14:=zdq7) (x15:=zdq9) (x16:=zg) (x17:=zg1) (x18:=zh) (x19:=zl) (x20:=zm) (x21:=zmx0) (x22:=zmx2) (x23:=zmx6) (x24:=zmx8) (x25:=zo) (x26:=zsec) (x27:=zth) (x28:=zy) (x29:=zyy)
   wqp
   wri
   wlh
   wn2
   om5
   wog
   wnx
   wjO
   wjP
   zhH
   zbE
   wxG
   wxy
   zwl
   wvp
   zaI
   wtt
   wpE
   om2
   om0
   om2
   om0
   r5
   (wnt r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (ws1 r12)
   (om3 r14)
   (wjE r16)
   (wku r18)
   (om4 r19)
   (om1 r19)
   (wxU r20)
   (wjR r22)
   r29
   (zsV r41)
   r42
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (wsd r49)
   (wnT r49)
   (wx8 r58)
   (wuo r59)
   (wsy r62)
   (zhz r65)
   (by clear*-no;omega)
   om6
   om8
   om6
   wjV
   om8
   zcE
   qrt
   zcE
   wxS
   zOC
   (by clear * -;omega)
   wsv
   wjV
   om8
   wuk
   zl3
   wyV
   zNY
   zN5
   wuk
   (by clear * -;omega)
   (by clear * -;omega)
   om8
   wjV
   zNY
   zl3
   wui
   wjV
   wjV
   qOc
   (by clear * -;omega)
   zkF
   xfU
   wjV
   xfU
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zmx0:ℤ:=(max (0) (2*zm-zth))
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (zth-zdq1-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(if 0<zg then 1 else 0)
  let zmx5:ℤ:=(if 0<zg1 then 1 else 0)
  let zmx6:ℤ:=(max (0) (zth-zdq1-zh-0))
  let zdq7:ℤ:=((1+zmx6)/2)
  let zmx8:ℤ:=(min (zg) (zg1))
  let zdq9:ℤ:=((zR-zT)/8)
  let zdq10:ℤ:=((zg1)/2)
  let zdq11:ℤ:=((za)/2)
  exact uClH (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq1) (x11:=zdq10) (x12:=zdq11) (x13:=zdq3) (x14:=zdq7) (x15:=zdq9) (x16:=zg) (x17:=zg1) (x18:=zh) (x19:=zl) (x20:=zm) (x21:=zmx0) (x22:=zmx2) (x23:=zmx4) (x24:=zmx5) (x25:=zmx6) (x26:=zmx8) (x27:=zo) (x28:=zsec) (x29:=zth) (x30:=zy) (x31:=zyy)
   wqp
   wri
   wlh
   wn2
   om5
   wog
   wnx
   wjO
   wjP
   wrx
   wqM
   zbE
   wxG
   wxy
   wvp
   zaI
   wtt
   wpE
   om0
   om0
   r5
   (wnt r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (ws1 r12)
   (om3 r14)
   (wjE r16)
   (om9 r18)
   (wku r18)
   (om4 r19)
   (om1 r19)
   (wxU r20)
   (wjR r22)
   r29
   (wuc r30)
   (wrY r30)
   (zdl r30)
   (wrj r30)
   (zbB r41)
   r42
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (wsd r49)
   (wnT r49)
   (wx8 r58)
   (wuo r59)
   (wsy r62)
   (zhz r65)
   (by clear*-no;omega)
   om6
   zl3
   om6
   zcE
   om8
   om8
   wjV
   wjV
   xAU
   wyV
   wsv
   wjV
   zdw
   zN5
   qrt
   wuk
   wjV
   qQ6
   zcE
   wjV
   wjV
   (by clear * -;omega)
   wxS
   zkF
   qQf
   wwu
   zk7
   om8
   zdw
   (by clear * -;omega)
   zl3
 ·let zmx0:ℤ:=(max (0) (2*zm-zth))
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (zth-zdq1-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(if 0<zg then 1 else 0)
  let zmx5:ℤ:=(if 0<zg1 then 1 else 0)
  let zmx6:ℤ:=(max (0) (zth-zdq1-zh-0))
  let zdq7:ℤ:=((1+zmx6)/2)
  let zmx8:ℤ:=(min (zg) (zg1))
  let zdq9:ℤ:=((zR-zT)/8)
  let zdq10:ℤ:=((zg1)/2)
  let zdq11:ℤ:=((za)/2)
  exact uClI (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq1) (x11:=zdq10) (x12:=zdq11) (x13:=zdq3) (x14:=zdq7) (x15:=zdq9) (x16:=zg) (x17:=zg1) (x18:=zh) (x19:=zl) (x20:=zm) (x21:=zmx0) (x22:=zmx2) (x23:=zmx4) (x24:=zmx5) (x25:=zmx6) (x26:=zmx8) (x27:=zo) (x28:=zsec) (x29:=zth) (x30:=zy) (x31:=zyy)
   wqp
   wri
   wlh
   wn2
   om5
   wog
   wnx
   wjO
   wjP
   zgi
   wrx
   wqM
   zhH
   zbE
   wxG
   wxy
   wvp
   zaI
   wtt
   wpE
   om0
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
   (ws1 r12)
   (om3 r14)
   (wjE r16)
   (om9 r18)
   (wku r18)
   (om4 r19)
   (om1 r19)
   (wxU r20)
   (wjR r22)
   r29
   (wuc r30)
   (zdl r30)
   (wrj r30)
   (zbB r41)
   r42
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (wsd r49)
   (wnT r49)
   (wx8 r58)
   (wuo r59)
   (wsy r62)
   (zhz r65)
   (by clear*-no;omega)
   om6
   zl3
   qrt
   om6
   om8
   wjV
   zcE
   om8
   wjV
   xAU
   wyV
   wsv
   zN5
   wuk
   qQ6
   jmm
   wxS
   zkF
   qQf
   (by clear * -;omega)
   zk7
   zkF
   om8
   wwu
   zNz
   wjV
   wyV
   zdw
 ·let zmx0:ℤ:=(max (0) (2*zm-zth))
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (zth-zdq1-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx8:ℤ:=(min (zg) (zg1))
  let zdq9:ℤ:=((zR-zT)/8)
  let zdq10:ℤ:=((zg1)/2)
  let zdq11:ℤ:=((za)/2)
  exact uClJ (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq1) (x11:=zdq10) (x12:=zdq11) (x13:=zdq3) (x14:=zdq9) (x15:=zg) (x16:=zg1) (x17:=zh) (x18:=zl) (x19:=zm) (x20:=zmx0) (x21:=zmx2) (x22:=zmx8) (x23:=zo) (x24:=zsec) (x25:=zth) (x26:=zy) (x27:=zyy)
   wqp
   wlh
   wn2
   om5
   wog
   wnx
   wjO
   wjP
   wvp
   wtt
   wpE
   om0
   om2
   om0
   r5
   (wtJ r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (zke r12)
   (om3 r14)
   (wjE r16)
   (wku r18)
   (om4 r19)
   (om1 r19)
   (wrn r20)
   (wjR r22)
   r29
   (wws r41)
   r42
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (zca r47)
   (wsd r49)
   (wnT r49)
   (wuo r59)
   (wsy r62)
   (zhz r65)
   (by clear*-no;omega)
   om6
   om6
   (by clear * -;omega)
   wsv
   qK6
   om8
   (by clear * -;omega)
   om8
   wjV
   wjV
   zkM
   (by clear * -;omega)
   xAU
   zk7
   zN5
   zN5
   zkM
   wuk
   (by clear * -;omega)
   zcE
   (by clear * -;omega)
   wjV
   wui
   wwu
   zN5
   om8
   om8
   wuk
   zl3
   qQ6
   zz2
   zOC
   wyV
   zl3
   wxS
   zdw
   zl3
 ·let zmx0:ℤ:=(max (0) (2*zm-zth))
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (zth-zdq1-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx8:ℤ:=(min (zg) (zg1))
  let zdq9:ℤ:=((zR-zT)/8)
  let zdq10:ℤ:=((zg1)/2)
  let zdq11:ℤ:=((za)/2)
  exact uClK (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq1) (x11:=zdq10) (x12:=zdq11) (x13:=zdq3) (x14:=zdq9) (x15:=zg) (x16:=zg1) (x17:=zh) (x18:=zl) (x19:=zm) (x20:=zmx0) (x21:=zmx2) (x22:=zmx8) (x23:=zo) (x24:=zsec) (x25:=zth) (x26:=zy) (x27:=zyy)
   wqp
   wri
   wlh
   wn2
   om5
   wog
   wnx
   wjO
   wjP
   zgi
   wvp
   zaI
   wtt
   wpE
   om0
   om0
   r5
   (wtJ r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (zke r12)
   (om3 r14)
   (wjE r16)
   (wku r18)
   (om4 r19)
   (om1 r19)
   (wrn r20)
   (wjR r22)
   r29
   (wws r41)
   r42
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (wsd r49)
   (wnT r49)
   (wuo r59)
   (wsy r62)
   (zhz r65)
   (by clear*-no;omega)
   om6
   om6
   zcE
   wxS
   wsv
   om8
   om8
   wjV
   xAU
   zl3
   zN5
   qQ6
   (by clear * -;omega)
   wyV
   (by clear * -;omega)
   wjV
   wui
   zcE
   om8
   zl3
   om8
   wjV
   zdw
   zNY
end ProximityPrize.SubmissionBinaryLower.uhf
end

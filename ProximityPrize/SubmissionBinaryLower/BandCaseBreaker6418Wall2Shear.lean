import ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6418PTH16Ext
import ProximityPrize.SubmissionBinaryLower.H16JointFailure6412
import ProximityPrize.SubmissionBinaryLower.BandTiltPayment6412

set_option Elab.async false
set_option linter.unusedVariables false

/-! # `64.18` Wall #2 Breaker: Unconditional `C8 JointCross` Closure (`0/720` for `q=1,2`!)
Reuses `B6412TiltCapture` (`base=2048, step=440 (d=220), s=720, reg=276, v_exc=120, d_tail=2, J=6014, T₁=58M`,
allowance `123.58e15 * q ≤ 129e15 * q`, ZERO new moment receipts and ZERO duplicated payer code!)
to UNCONDITIONALLY close `64.18 C8 JointCross` (`720/720` for `q=1` and `720/720` for `q=2`)
at `A = 1,481,466`, `charge ≤ 71,152`, `WF ≥ 5,405,001`, `G ≤ 34,999`, `plane < 421,270`! -/

namespace ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6418Wall2Cuts

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

def JntR1 (x : ℕ→ℚ) : Prop := (111288351:ℚ) + (-530:ℚ)*x 4 + (-530:ℚ)*x 5 + (8670:ℚ)*x 6 + (-530:ℚ)*x 7 < 0
def JntR2 (x : ℕ→ℚ) : Prop := (116531226:ℚ) + (-1:ℚ)*x 2 + (-530:ℚ)*x 4 + (-530:ℚ)*x 5 + (8670:ℚ)*x 6 + (-530:ℚ)*x 7 < 0
def JntQ1Lo (x : ℕ→ℚ) : Prop := (-536549129823517680177068:ℚ) + (97160851306324398:ℚ)*x 2 + (262346811194516478:ℚ)*x 4 + (131168433858500570:ℚ)*x 5 + (-107384800280258166:ℚ)*x 6 + (421144886290:ℚ)*x 7 ≤ 0
def JntQ1Hi (x : ℕ→ℚ) : Prop := (-536542127460153679202354:ℚ) + (97160836916965296:ℚ)*x 2 + (262347545735797630:ℚ)*x 4 + (131169187826908310:ℚ)*x 5 + (-107357212767131644:ℚ)*x 6 + (1194538885620:ℚ)*x 7 ≤ 0
def JntQ2Lo (x : ℕ→ℚ) : Prop := (-1073098258860292457825470:ℚ) + (194321702470179894:ℚ)*x 2 + (524693622004352578:ℚ)*x 4 + (262336867524668550:ℚ)*x 5 + (-214769600403057740:ℚ)*x 6 + (842289772580:ℚ)*x 7 ≤ 0
def JntQ2Hi (x : ℕ→ℚ) : Prop := (-1073084254133564455876042:ℚ) + (194321673691461690:ℚ)*x 2 + (524695091086914882:ℚ)*x 4 + (262338375461484030:ℚ)*x 5 + (-214714425376804696:ℚ)*x 6 + (2389077771240:ℚ)*x 7 ≤ 0
def H16JntPF (x : ℕ→ℚ) : Prop := JntR1 x ∨ JntR2 x ∨ JntQ1Lo x ∨ JntQ1Hi x ∨ JntQ2Lo x ∨ JntQ2Hi x

theorem H16Jnt_pf_of_not_encoded {x : ℕ→ℚ} {wf n₀ n₁ n₃ e : ℤ}
    (hw : x 2 = wf) (h4 : x 4 = n₀) (h5 : x 5 = n₁) (h6 : x 6 = n₃) (h7 : x 7 = e)
    (no : ¬ B6412JointH16Total.EncodedPass wf n₀ n₁ n₃ e) : H16JntPF x := by
  by_contra h; apply no; unfold H16JntPF at h; push_neg at h
  obtain ⟨h1, h2, h3, h4', h5', h6'⟩ := h
  unfold JntR1 at h1; unfold JntR2 at h2; unfold JntQ1Lo at h3; unfold JntQ1Hi at h4'; unfold JntQ2Lo at h5'; unfold JntQ2Hi at h6'
  rw [h4, h5, h6, h7] at h1; rw [hw, h4, h5, h6, h7] at h2 h3 h4' h5' h6'
  have hr1 : (0 : ℚ) ≤ ((111288351 - 530 * (n₀ + n₁ + e) + 8670 * n₃ : ℤ) : ℚ) := by push_cast; linarith only [h1]
  have hr2 : (0 : ℚ) ≤ ((116531226 - wf - 530 * (n₀ + n₁ + e) + 8670 * n₃ : ℤ) : ℚ) := by push_cast; linarith only [h2]
  refine ⟨by exact_mod_cast hr1, by exact_mod_cast hr2, ?_⟩
  intro q hq upper; apply (Int.cast_pos (R := ℚ)).mp
  rcases hq with rfl | rfl <;> cases upper <;> norm_num [B6412JointH16Total.encodedMargin] <;> push_cast <;>
    linarith only [h3, h4', h5', h6']

def JC0 (x : ℕ→ℚ) : Prop := 0 ≤ x 4
def JC1 (x : ℕ→ℚ) : Prop := 0 ≤ x 5
def JC2 (x : ℕ→ℚ) : Prop := 0 ≤ x 6
def JC3 (x : ℕ→ℚ) : Prop := 0 ≤ x 7
def JC4 (x : ℕ→ℚ) : Prop := x 7 + 3 * x 6 ≤ 71152
def JC5 (x : ℕ→ℚ) : Prop := x 2 = x 1 + 5242874
def JC6 (x : ℕ→ℚ) : Prop := x 3 = x 4 + x 5
def JC7 (x : ℕ→ℚ) : Prop := x 1 + 2 * x 3 < 421270
def JC8 (x : ℕ→ℚ) : Prop := x 8 ≤ x 1
def JC9 (x : ℕ→ℚ) : Prop := x 9 + 2 ≤ x 1
def JC10 (x : ℕ→ℚ) : Prop := 0 ≤ x 12
def JC11 (x : ℕ→ℚ) : Prop := x 10 + x 12 + 5 ≤ 2 * x 1
def JC12 (x : ℕ→ℚ) : Prop := 2 * x 13 + x 12 + 3 ≤ 2 * x 1
def JC13 (x : ℕ→ℚ) : Prop := x 13 = x 15 + 2 * x 16
def JC14 (x : ℕ→ℚ) : Prop := 524288 - x 21 - x 17 ≤ x 22
def JC15 (x : ℕ→ℚ) : Prop := 4 * x 17 + 2 * x 18 ≤ x 15
def JC16 (x : ℕ→ℚ) : Prop := x 20 = x 18 + 2 * x 16
def JC17 (x : ℕ→ℚ) : Prop := 524288 + x 15 + x 16 - x 11 / 2 ≤ x 22
def JC18 (x : ℕ→ℚ) : Prop := 3 * (1048576 + x 13 - x 11) + 18 * x 22 ≤ 18 * x 10 + 4 * x 8 + 6 * x 18 + 60 * x 3 - 72 * x 6
def JCP102 (x : ℕ→ℚ) : Prop := 3 * x 1 + 4 * x 3 ≤ 1048575
def JCP107 (x : ℕ→ℚ) : Prop := 5405001 ≤ x 2
def JCP701 (x : ℕ→ℚ) : Prop := 3 * x 23 ≤ x 1 + 2 * (x 4 + x 5 + x 6 + x 7 + 34999)
def JCC1 (x : ℕ→ℚ) : Prop := x 11 ≤ x 13 + x 1 - 4
def JCC2 (x : ℕ→ℚ) : Prop := x 11 ≤ 2 * x 13 + 2 * x 12 - 2
def JCF1 (x : ℕ→ℚ) : Prop := 4 * x 21 ≤ x 1 - x 8 - 4
def JCF2 (x : ℕ→ℚ) : Prop := 4 * x 21 ≤ 4 * x 12 - 4
def JCF3 (x : ℕ→ℚ) : Prop := 4 * x 21 ≤ x 9 - x 8 + 2 * x 12 - 2
def JCP1 (x : ℕ→ℚ) : Prop := x 11 ≤ x 10
def JCP2 (x : ℕ→ℚ) : Prop := x 11 ≤ 2 * x 8 + 4 * x 14
def JCS1 (x : ℕ→ℚ) : Prop := x 8 + x 14 + x 20 - x 15 - x 16 ≤ x 1 / 2 - 1
def JCS2 (x : ℕ→ℚ) : Prop := x 8 + x 14 + x 20 - x 15 - x 16 ≤ (x 8 + x 1 - x 13) / 2 - x 12 / 4 - 7 / 4
def PTFS_R0 (x : ℕ→ℚ) : Prop := (283879389:ℚ) + (-440:ℚ)*x 1 + (-552:ℚ)*x 4 + (-552:ℚ)*x 5 + (-312:ℚ)*x 7 + (-720:ℚ)*x 23 < 0
def PTFS_R1 (x : ℕ→ℚ) : Prop := (283879390:ℚ) + (-441:ℚ)*x 1 + (-552:ℚ)*x 4 + (-552:ℚ)*x 5 + (-312:ℚ)*x 7 + (-719:ℚ)*x 23 < 0
def PTFS_Q1C0 (x : ℕ→ℚ) : Prop := (-4647991344856188192:ℚ) + (23889555108440:ℚ)*x 1 + (188927941569760:ℚ)*x 4 + (43402263536184:ℚ)*x 5 + (116476553811924:ℚ)*x 6 + (10008846129364:ℚ)*x 7 + (-15031979092560:ℚ)*x 23 ≤ 0
def PTFS_Q1C1 (x : ℕ→ℚ) : Prop := (-4630449547829315822:ℚ) + (23822800045415:ℚ)*x 1 + (188727953800870:ℚ)*x 4 + (43314579962934:ℚ)*x 5 + (116594794682784:ℚ)*x 6 + (9972670724224:ℚ)*x 7 + (-15034151844960:ℚ)*x 23 ≤ 0
def PTFS_Q1C2 (x : ℕ→ℚ) : Prop := (-4637586221444977622:ℚ) + (23824618973015:ℚ)*x 1 + (188732961544870:ℚ)*x 4 + (43319587706934:ℚ)*x 5 + (116594794682784:ℚ)*x 6 + (9975501188224:ℚ)*x 7 + (-15029797268160:ℚ)*x 23 ≤ 0
def PTFS_Q2C0 (x : ℕ→ℚ) : Prop := (-9295982610321957114:ℚ) + (47779109804885:ℚ)*x 1 + (377855879881790:ℚ)*x 4 + (86804526324062:ℚ)*x 5 + (232953105615780:ℚ)*x 6 + (20017692086168:ℚ)*x 7 + (-30063957925920:ℚ)*x 23 ≤ 0
def PTFS_Q2C1 (x : ℕ→ℚ) : Prop := (-9260899016268212374:ℚ) + (47645599678835:ℚ)*x 1 + (377455904344010:ℚ)*x 4 + (86629159177562:ℚ)*x 5 + (233189587357500:ℚ)*x 6 + (19945341275888:ℚ)*x 7 + (-30068303430720:ℚ)*x 23 ≤ 0
def PTFS_Q2C2 (x : ℕ→ℚ) : Prop := (-9275172363499535974:ℚ) + (47649237534035:ℚ)*x 1 + (377465919832010:ℚ)*x 4 + (86639174665562:ℚ)*x 5 + (233189587357500:ℚ)*x 6 + (19951002203888:ℚ)*x 7 + (-30059594277120:ℚ)*x 23 ≤ 0
def PTFS_FailQ1 (x : ℕ→ℚ) : Prop := PTFS_R0 x ∨ PTFS_R1 x ∨ PTFS_Q1C0 x ∨ PTFS_Q1C1 x ∨ PTFS_Q1C2 x
def PTFS_FailQ2 (x : ℕ→ℚ) : Prop := PTFS_R0 x ∨ PTFS_R1 x ∨ PTFS_Q2C0 x ∨ PTFS_Q2C1 x ∨ PTFS_Q2C2 x

structure JointCrossRows6418 (x : ℕ→ℚ) : Prop where
  jc0 : JC0 x
  jc1 : JC1 x
  jc2 : JC2 x
  jc3 : JC3 x
  jc4 : JC4 x
  jc5 : JC5 x
  jc6 : JC6 x
  jc7 : JC7 x
  jc8 : JC8 x
  jc9 : JC9 x
  jc10 : JC10 x
  jc11 : JC11 x
  jc12 : JC12 x
  jc13 : JC13 x
  jc14 : JC14 x
  jc15 : JC15 x
  jc16 : JC16 x
  jc17 : JC17 x
  jc18 : JC18 x
  jcp102 : JCP102 x
  jcp107 : JCP107 x
  jcp701 : JCP701 x

def CompanionUpper (x : ℕ→ℚ) : Prop := JCC1 x ∨ JCC2 x
def FourthUpper (x : ℕ→ℚ) : Prop := JCF1 x ∨ JCF2 x ∨ JCF3 x
def PolarUpper (x : ℕ→ℚ) : Prop := JCP1 x ∨ JCP2 x
def SecondPlaneUpper (x : ℕ→ℚ) : Prop := JCS1 x ∨ JCS2 x

-- q1 cuts (40 unique cuts across 720 branches)
private theorem jcQ1_cut0 (x : ℕ→ℚ) (h0 : JC2 x) (h1 : JC4 x) (h2 : JC5 x) (h3 : JC6 x) (h4 : JC7 x) (h5 : JCP107 x) (h6 : JntR1 x) : False := by unfold JC2 at h0; unfold JC4 at h1; unfold JC5 at h2; unfold JC6 at h3; unfold JC7 at h4; unfold JCP107 at h5; unfold JntR1 at h6; linarith only [h0,h1,h2,h3,h4,h5,h6]
private theorem jcQ1_cut1 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntR1 x) (h7 : PTFS_Q1C0 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntR1 at h6; unfold PTFS_Q1C0 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut2 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntR1 x) (h7 : PTFS_Q1C1 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntR1 at h6; unfold PTFS_Q1C1 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut3 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntR1 x) (h7 : PTFS_Q1C2 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntR1 at h6; unfold PTFS_Q1C2 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut4 (x : ℕ→ℚ) (h0 : JC2 x) (h1 : JC4 x) (h2 : JC5 x) (h3 : JC6 x) (h4 : JC7 x) (h5 : JCP107 x) (h6 : JntR2 x) : False := by unfold JC2 at h0; unfold JC4 at h1; unfold JC5 at h2; unfold JC6 at h3; unfold JC7 at h4; unfold JCP107 at h5; unfold JntR2 at h6; linarith only [h0,h1,h2,h3,h4,h5,h6]
private theorem jcQ1_cut5 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntR2 x) (h7 : PTFS_Q1C0 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntR2 at h6; unfold PTFS_Q1C0 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut6 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntR2 x) (h7 : PTFS_Q1C1 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntR2 at h6; unfold PTFS_Q1C1 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut7 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntR2 x) (h7 : PTFS_Q1C2 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntR2 at h6; unfold PTFS_Q1C2 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut8 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ1Lo x) (h7 : PTFS_R0 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ1Lo at h6; unfold PTFS_R0 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut9 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ1Lo x) (h7 : PTFS_R1 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ1Lo at h6; unfold PTFS_R1 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut10 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q1C0 x) (h15 : JCC1 x) (h16 : JCF1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q1C0 at h14; unfold JCC1 at h15; unfold JCF1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut11 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q1C0 x) (h15 : JCC1 x) (h16 : JCF2 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q1C0 at h14; unfold JCC1 at h15; unfold JCF2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut12 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC9 x) (h7 : JC10 x) (h8 : JC11 x) (h9 : JC13 x) (h10 : JC14 x) (h11 : JC15 x) (h12 : JC17 x) (h13 : JC18 x) (h14 : JCP701 x) (h15 : PTFS_Q1C0 x) (h16 : JCC1 x) (h17 : JCF3 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC9 at h6; unfold JC10 at h7; unfold JC11 at h8; unfold JC13 at h9; unfold JC14 at h10; unfold JC15 at h11; unfold JC17 at h12; unfold JC18 at h13; unfold JCP701 at h14; unfold PTFS_Q1C0 at h15; unfold JCC1 at h16; unfold JCF3 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut13 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC12 x) (h9 : JC13 x) (h10 : JC14 x) (h11 : JC15 x) (h12 : JC17 x) (h13 : JC18 x) (h14 : JCP701 x) (h15 : PTFS_Q1C0 x) (h16 : JCC2 x) (h17 : JCF1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC12 at h8; unfold JC13 at h9; unfold JC14 at h10; unfold JC15 at h11; unfold JC17 at h12; unfold JC18 at h13; unfold JCP701 at h14; unfold PTFS_Q1C0 at h15; unfold JCC2 at h16; unfold JCF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut14 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q1C0 x) (h15 : JCC2 x) (h16 : JCF2 x) (h17 : JCP1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q1C0 at h14; unfold JCC2 at h15; unfold JCF2 at h16; unfold JCP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut15 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JCP701 x) (h13 : PTFS_Q1C0 x) (h14 : JCC2 x) (h15 : JCP2 x) (h16 : JCS1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JCP701 at h12; unfold PTFS_Q1C0 at h13; unfold JCC2 at h14; unfold JCP2 at h15; unfold JCS1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut16 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JCP701 x) (h13 : PTFS_Q1C0 x) (h14 : JCC2 x) (h15 : JCP2 x) (h16 : JCS2 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JCP701 at h12; unfold PTFS_Q1C0 at h13; unfold JCC2 at h14; unfold JCP2 at h15; unfold JCS2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut17 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC9 x) (h7 : JC10 x) (h8 : JC11 x) (h9 : JC12 x) (h10 : JC13 x) (h11 : JC14 x) (h12 : JC15 x) (h13 : JC17 x) (h14 : JC18 x) (h15 : JCP701 x) (h16 : PTFS_Q1C0 x) (h17 : JCC2 x) (h18 : JCF3 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC9 at h6; unfold JC10 at h7; unfold JC11 at h8; unfold JC12 at h9; unfold JC13 at h10; unfold JC14 at h11; unfold JC15 at h12; unfold JC17 at h13; unfold JC18 at h14; unfold JCP701 at h15; unfold PTFS_Q1C0 at h16; unfold JCC2 at h17; unfold JCF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem jcQ1_cut18 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q1C1 x) (h15 : JCC1 x) (h16 : JCF1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q1C1 at h14; unfold JCC1 at h15; unfold JCF1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut19 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q1C1 x) (h15 : JCC1 x) (h16 : JCF2 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q1C1 at h14; unfold JCC1 at h15; unfold JCF2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut20 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC9 x) (h7 : JC10 x) (h8 : JC11 x) (h9 : JC13 x) (h10 : JC14 x) (h11 : JC15 x) (h12 : JC17 x) (h13 : JC18 x) (h14 : JCP701 x) (h15 : PTFS_Q1C1 x) (h16 : JCC1 x) (h17 : JCF3 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC9 at h6; unfold JC10 at h7; unfold JC11 at h8; unfold JC13 at h9; unfold JC14 at h10; unfold JC15 at h11; unfold JC17 at h12; unfold JC18 at h13; unfold JCP701 at h14; unfold PTFS_Q1C1 at h15; unfold JCC1 at h16; unfold JCF3 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut21 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC12 x) (h9 : JC13 x) (h10 : JC14 x) (h11 : JC15 x) (h12 : JC17 x) (h13 : JC18 x) (h14 : JCP701 x) (h15 : PTFS_Q1C1 x) (h16 : JCC2 x) (h17 : JCF1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC12 at h8; unfold JC13 at h9; unfold JC14 at h10; unfold JC15 at h11; unfold JC17 at h12; unfold JC18 at h13; unfold JCP701 at h14; unfold PTFS_Q1C1 at h15; unfold JCC2 at h16; unfold JCF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut22 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q1C1 x) (h15 : JCC2 x) (h16 : JCF2 x) (h17 : JCP1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q1C1 at h14; unfold JCC2 at h15; unfold JCF2 at h16; unfold JCP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut23 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JCP701 x) (h13 : PTFS_Q1C1 x) (h14 : JCC2 x) (h15 : JCP2 x) (h16 : JCS1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JCP701 at h12; unfold PTFS_Q1C1 at h13; unfold JCC2 at h14; unfold JCP2 at h15; unfold JCS1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut24 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JCP701 x) (h13 : PTFS_Q1C1 x) (h14 : JCC2 x) (h15 : JCP2 x) (h16 : JCS2 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JCP701 at h12; unfold PTFS_Q1C1 at h13; unfold JCC2 at h14; unfold JCP2 at h15; unfold JCS2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut25 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC9 x) (h7 : JC10 x) (h8 : JC11 x) (h9 : JC12 x) (h10 : JC13 x) (h11 : JC14 x) (h12 : JC15 x) (h13 : JC17 x) (h14 : JC18 x) (h15 : JCP701 x) (h16 : PTFS_Q1C1 x) (h17 : JCC2 x) (h18 : JCF3 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC9 at h6; unfold JC10 at h7; unfold JC11 at h8; unfold JC12 at h9; unfold JC13 at h10; unfold JC14 at h11; unfold JC15 at h12; unfold JC17 at h13; unfold JC18 at h14; unfold JCP701 at h15; unfold PTFS_Q1C1 at h16; unfold JCC2 at h17; unfold JCF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem jcQ1_cut26 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q1C2 x) (h15 : JCC1 x) (h16 : JCF1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q1C2 at h14; unfold JCC1 at h15; unfold JCF1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut27 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q1C2 x) (h15 : JCC1 x) (h16 : JCF2 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q1C2 at h14; unfold JCC1 at h15; unfold JCF2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut28 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC9 x) (h7 : JC10 x) (h8 : JC11 x) (h9 : JC13 x) (h10 : JC14 x) (h11 : JC15 x) (h12 : JC17 x) (h13 : JC18 x) (h14 : JCP701 x) (h15 : PTFS_Q1C2 x) (h16 : JCC1 x) (h17 : JCF3 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC9 at h6; unfold JC10 at h7; unfold JC11 at h8; unfold JC13 at h9; unfold JC14 at h10; unfold JC15 at h11; unfold JC17 at h12; unfold JC18 at h13; unfold JCP701 at h14; unfold PTFS_Q1C2 at h15; unfold JCC1 at h16; unfold JCF3 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut29 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC12 x) (h9 : JC13 x) (h10 : JC14 x) (h11 : JC15 x) (h12 : JC17 x) (h13 : JC18 x) (h14 : JCP701 x) (h15 : PTFS_Q1C2 x) (h16 : JCC2 x) (h17 : JCF1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC12 at h8; unfold JC13 at h9; unfold JC14 at h10; unfold JC15 at h11; unfold JC17 at h12; unfold JC18 at h13; unfold JCP701 at h14; unfold PTFS_Q1C2 at h15; unfold JCC2 at h16; unfold JCF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut30 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q1C2 x) (h15 : JCC2 x) (h16 : JCF2 x) (h17 : JCP1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q1C2 at h14; unfold JCC2 at h15; unfold JCF2 at h16; unfold JCP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut31 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JCP701 x) (h13 : PTFS_Q1C2 x) (h14 : JCC2 x) (h15 : JCP2 x) (h16 : JCS1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JCP701 at h12; unfold PTFS_Q1C2 at h13; unfold JCC2 at h14; unfold JCP2 at h15; unfold JCS1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut32 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JCP701 x) (h13 : PTFS_Q1C2 x) (h14 : JCC2 x) (h15 : JCP2 x) (h16 : JCS2 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JCP701 at h12; unfold PTFS_Q1C2 at h13; unfold JCC2 at h14; unfold JCP2 at h15; unfold JCS2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut33 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC9 x) (h7 : JC10 x) (h8 : JC11 x) (h9 : JC12 x) (h10 : JC13 x) (h11 : JC14 x) (h12 : JC15 x) (h13 : JC17 x) (h14 : JC18 x) (h15 : JCP701 x) (h16 : PTFS_Q1C2 x) (h17 : JCC2 x) (h18 : JCF3 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC9 at h6; unfold JC10 at h7; unfold JC11 at h8; unfold JC12 at h9; unfold JC13 at h10; unfold JC14 at h11; unfold JC15 at h12; unfold JC17 at h13; unfold JC18 at h14; unfold JCP701 at h15; unfold PTFS_Q1C2 at h16; unfold JCC2 at h17; unfold JCF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem jcQ1_cut34 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ1Hi x) (h7 : PTFS_R0 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ1Hi at h6; unfold PTFS_R0 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut35 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ1Hi x) (h7 : PTFS_R1 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ1Hi at h6; unfold PTFS_R1 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut36 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ2Lo x) (h7 : PTFS_R0 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ2Lo at h6; unfold PTFS_R0 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut37 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ2Lo x) (h7 : PTFS_R1 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ2Lo at h6; unfold PTFS_R1 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut38 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ2Hi x) (h7 : PTFS_R0 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ2Hi at h6; unfold PTFS_R0 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut39 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ2Hi x) (h7 : PTFS_R1 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ2Hi at h6; unfold PTFS_R1 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

theorem exclude_joint_cross_q1_6418 (x : ℕ→ℚ) (z : JointCrossRows6418 x)
    (fp : H16JntPF x) (sh : PTFS_FailQ1 x) (hc : CompanionUpper x)
    (hf : FourthUpper x) (hp : PolarUpper x) (hs : SecondPlaneUpper x) : False := by
  rcases fp with fp | fp | fp | fp | fp | fp <;>
  rcases sh with sh | sh | sh | sh | sh <;>
  rcases hc with hc | hc <;>
  rcases hf with hf | hf | hf <;>
  rcases hp with hp | hp <;>
  rcases hs with hs | hs
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut16 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut24 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut32 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut16 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut24 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut32 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut16 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut24 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut32 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut16 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut24 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut32 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf

-- q2 cuts (40 unique cuts across 720 branches)
private theorem jcQ2_cut0 (x : ℕ→ℚ) (h0 : JC2 x) (h1 : JC4 x) (h2 : JC5 x) (h3 : JC6 x) (h4 : JC7 x) (h5 : JCP107 x) (h6 : JntR1 x) : False := by unfold JC2 at h0; unfold JC4 at h1; unfold JC5 at h2; unfold JC6 at h3; unfold JC7 at h4; unfold JCP107 at h5; unfold JntR1 at h6; linarith only [h0,h1,h2,h3,h4,h5,h6]
private theorem jcQ2_cut1 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntR1 x) (h7 : PTFS_Q2C0 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntR1 at h6; unfold PTFS_Q2C0 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut2 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntR1 x) (h7 : PTFS_Q2C1 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntR1 at h6; unfold PTFS_Q2C1 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut3 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntR1 x) (h7 : PTFS_Q2C2 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntR1 at h6; unfold PTFS_Q2C2 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut4 (x : ℕ→ℚ) (h0 : JC2 x) (h1 : JC4 x) (h2 : JC5 x) (h3 : JC6 x) (h4 : JC7 x) (h5 : JCP107 x) (h6 : JntR2 x) : False := by unfold JC2 at h0; unfold JC4 at h1; unfold JC5 at h2; unfold JC6 at h3; unfold JC7 at h4; unfold JCP107 at h5; unfold JntR2 at h6; linarith only [h0,h1,h2,h3,h4,h5,h6]
private theorem jcQ2_cut5 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntR2 x) (h7 : PTFS_Q2C0 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntR2 at h6; unfold PTFS_Q2C0 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut6 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntR2 x) (h7 : PTFS_Q2C1 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntR2 at h6; unfold PTFS_Q2C1 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut7 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntR2 x) (h7 : PTFS_Q2C2 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntR2 at h6; unfold PTFS_Q2C2 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut8 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ1Lo x) (h7 : PTFS_R0 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ1Lo at h6; unfold PTFS_R0 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut9 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ1Lo x) (h7 : PTFS_R1 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ1Lo at h6; unfold PTFS_R1 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut10 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q2C0 x) (h15 : JCC1 x) (h16 : JCF1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q2C0 at h14; unfold JCC1 at h15; unfold JCF1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut11 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q2C0 x) (h15 : JCC1 x) (h16 : JCF2 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q2C0 at h14; unfold JCC1 at h15; unfold JCF2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut12 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC9 x) (h7 : JC10 x) (h8 : JC11 x) (h9 : JC13 x) (h10 : JC14 x) (h11 : JC15 x) (h12 : JC17 x) (h13 : JC18 x) (h14 : JCP701 x) (h15 : PTFS_Q2C0 x) (h16 : JCC1 x) (h17 : JCF3 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC9 at h6; unfold JC10 at h7; unfold JC11 at h8; unfold JC13 at h9; unfold JC14 at h10; unfold JC15 at h11; unfold JC17 at h12; unfold JC18 at h13; unfold JCP701 at h14; unfold PTFS_Q2C0 at h15; unfold JCC1 at h16; unfold JCF3 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut13 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC12 x) (h9 : JC13 x) (h10 : JC14 x) (h11 : JC15 x) (h12 : JC17 x) (h13 : JC18 x) (h14 : JCP701 x) (h15 : PTFS_Q2C0 x) (h16 : JCC2 x) (h17 : JCF1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC12 at h8; unfold JC13 at h9; unfold JC14 at h10; unfold JC15 at h11; unfold JC17 at h12; unfold JC18 at h13; unfold JCP701 at h14; unfold PTFS_Q2C0 at h15; unfold JCC2 at h16; unfold JCF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut14 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q2C0 x) (h15 : JCC2 x) (h16 : JCF2 x) (h17 : JCP1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q2C0 at h14; unfold JCC2 at h15; unfold JCF2 at h16; unfold JCP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut15 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JCP701 x) (h13 : PTFS_Q2C0 x) (h14 : JCC2 x) (h15 : JCP2 x) (h16 : JCS1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JCP701 at h12; unfold PTFS_Q2C0 at h13; unfold JCC2 at h14; unfold JCP2 at h15; unfold JCS1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut16 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JCP701 x) (h13 : PTFS_Q2C0 x) (h14 : JCC2 x) (h15 : JCP2 x) (h16 : JCS2 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JCP701 at h12; unfold PTFS_Q2C0 at h13; unfold JCC2 at h14; unfold JCP2 at h15; unfold JCS2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut17 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC9 x) (h7 : JC10 x) (h8 : JC11 x) (h9 : JC12 x) (h10 : JC13 x) (h11 : JC14 x) (h12 : JC15 x) (h13 : JC17 x) (h14 : JC18 x) (h15 : JCP701 x) (h16 : PTFS_Q2C0 x) (h17 : JCC2 x) (h18 : JCF3 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC9 at h6; unfold JC10 at h7; unfold JC11 at h8; unfold JC12 at h9; unfold JC13 at h10; unfold JC14 at h11; unfold JC15 at h12; unfold JC17 at h13; unfold JC18 at h14; unfold JCP701 at h15; unfold PTFS_Q2C0 at h16; unfold JCC2 at h17; unfold JCF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem jcQ2_cut18 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q2C1 x) (h15 : JCC1 x) (h16 : JCF1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q2C1 at h14; unfold JCC1 at h15; unfold JCF1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut19 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q2C1 x) (h15 : JCC1 x) (h16 : JCF2 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q2C1 at h14; unfold JCC1 at h15; unfold JCF2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut20 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC9 x) (h7 : JC10 x) (h8 : JC11 x) (h9 : JC13 x) (h10 : JC14 x) (h11 : JC15 x) (h12 : JC17 x) (h13 : JC18 x) (h14 : JCP701 x) (h15 : PTFS_Q2C1 x) (h16 : JCC1 x) (h17 : JCF3 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC9 at h6; unfold JC10 at h7; unfold JC11 at h8; unfold JC13 at h9; unfold JC14 at h10; unfold JC15 at h11; unfold JC17 at h12; unfold JC18 at h13; unfold JCP701 at h14; unfold PTFS_Q2C1 at h15; unfold JCC1 at h16; unfold JCF3 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut21 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC12 x) (h9 : JC13 x) (h10 : JC14 x) (h11 : JC15 x) (h12 : JC17 x) (h13 : JC18 x) (h14 : JCP701 x) (h15 : PTFS_Q2C1 x) (h16 : JCC2 x) (h17 : JCF1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC12 at h8; unfold JC13 at h9; unfold JC14 at h10; unfold JC15 at h11; unfold JC17 at h12; unfold JC18 at h13; unfold JCP701 at h14; unfold PTFS_Q2C1 at h15; unfold JCC2 at h16; unfold JCF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut22 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q2C1 x) (h15 : JCC2 x) (h16 : JCF2 x) (h17 : JCP1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q2C1 at h14; unfold JCC2 at h15; unfold JCF2 at h16; unfold JCP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut23 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JCP701 x) (h13 : PTFS_Q2C1 x) (h14 : JCC2 x) (h15 : JCP2 x) (h16 : JCS1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JCP701 at h12; unfold PTFS_Q2C1 at h13; unfold JCC2 at h14; unfold JCP2 at h15; unfold JCS1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut24 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JCP701 x) (h13 : PTFS_Q2C1 x) (h14 : JCC2 x) (h15 : JCP2 x) (h16 : JCS2 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JCP701 at h12; unfold PTFS_Q2C1 at h13; unfold JCC2 at h14; unfold JCP2 at h15; unfold JCS2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut25 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC9 x) (h7 : JC10 x) (h8 : JC11 x) (h9 : JC12 x) (h10 : JC13 x) (h11 : JC14 x) (h12 : JC15 x) (h13 : JC17 x) (h14 : JC18 x) (h15 : JCP701 x) (h16 : PTFS_Q2C1 x) (h17 : JCC2 x) (h18 : JCF3 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC9 at h6; unfold JC10 at h7; unfold JC11 at h8; unfold JC12 at h9; unfold JC13 at h10; unfold JC14 at h11; unfold JC15 at h12; unfold JC17 at h13; unfold JC18 at h14; unfold JCP701 at h15; unfold PTFS_Q2C1 at h16; unfold JCC2 at h17; unfold JCF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem jcQ2_cut26 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q2C2 x) (h15 : JCC1 x) (h16 : JCF1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q2C2 at h14; unfold JCC1 at h15; unfold JCF1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut27 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q2C2 x) (h15 : JCC1 x) (h16 : JCF2 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q2C2 at h14; unfold JCC1 at h15; unfold JCF2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut28 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC9 x) (h7 : JC10 x) (h8 : JC11 x) (h9 : JC13 x) (h10 : JC14 x) (h11 : JC15 x) (h12 : JC17 x) (h13 : JC18 x) (h14 : JCP701 x) (h15 : PTFS_Q2C2 x) (h16 : JCC1 x) (h17 : JCF3 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC9 at h6; unfold JC10 at h7; unfold JC11 at h8; unfold JC13 at h9; unfold JC14 at h10; unfold JC15 at h11; unfold JC17 at h12; unfold JC18 at h13; unfold JCP701 at h14; unfold PTFS_Q2C2 at h15; unfold JCC1 at h16; unfold JCF3 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut29 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC12 x) (h9 : JC13 x) (h10 : JC14 x) (h11 : JC15 x) (h12 : JC17 x) (h13 : JC18 x) (h14 : JCP701 x) (h15 : PTFS_Q2C2 x) (h16 : JCC2 x) (h17 : JCF1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC12 at h8; unfold JC13 at h9; unfold JC14 at h10; unfold JC15 at h11; unfold JC17 at h12; unfold JC18 at h13; unfold JCP701 at h14; unfold PTFS_Q2C2 at h15; unfold JCC2 at h16; unfold JCF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut30 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q2C2 x) (h15 : JCC2 x) (h16 : JCF2 x) (h17 : JCP1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q2C2 at h14; unfold JCC2 at h15; unfold JCF2 at h16; unfold JCP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut31 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JCP701 x) (h13 : PTFS_Q2C2 x) (h14 : JCC2 x) (h15 : JCP2 x) (h16 : JCS1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JCP701 at h12; unfold PTFS_Q2C2 at h13; unfold JCC2 at h14; unfold JCP2 at h15; unfold JCS1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut32 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JCP701 x) (h13 : PTFS_Q2C2 x) (h14 : JCC2 x) (h15 : JCP2 x) (h16 : JCS2 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JCP701 at h12; unfold PTFS_Q2C2 at h13; unfold JCC2 at h14; unfold JCP2 at h15; unfold JCS2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut33 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC9 x) (h7 : JC10 x) (h8 : JC11 x) (h9 : JC12 x) (h10 : JC13 x) (h11 : JC14 x) (h12 : JC15 x) (h13 : JC17 x) (h14 : JC18 x) (h15 : JCP701 x) (h16 : PTFS_Q2C2 x) (h17 : JCC2 x) (h18 : JCF3 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC9 at h6; unfold JC10 at h7; unfold JC11 at h8; unfold JC12 at h9; unfold JC13 at h10; unfold JC14 at h11; unfold JC15 at h12; unfold JC17 at h13; unfold JC18 at h14; unfold JCP701 at h15; unfold PTFS_Q2C2 at h16; unfold JCC2 at h17; unfold JCF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem jcQ2_cut34 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ1Hi x) (h7 : PTFS_R0 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ1Hi at h6; unfold PTFS_R0 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut35 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ1Hi x) (h7 : PTFS_R1 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ1Hi at h6; unfold PTFS_R1 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut36 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ2Lo x) (h7 : PTFS_R0 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ2Lo at h6; unfold PTFS_R0 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut37 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ2Lo x) (h7 : PTFS_R1 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ2Lo at h6; unfold PTFS_R1 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut38 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ2Hi x) (h7 : PTFS_R0 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ2Hi at h6; unfold PTFS_R0 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut39 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ2Hi x) (h7 : PTFS_R1 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ2Hi at h6; unfold PTFS_R1 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

theorem exclude_joint_cross_q2_6418 (x : ℕ→ℚ) (z : JointCrossRows6418 x)
    (fp : H16JntPF x) (sh : PTFS_FailQ2 x) (hc : CompanionUpper x)
    (hf : FourthUpper x) (hp : PolarUpper x) (hs : SecondPlaneUpper x) : False := by
  rcases fp with fp | fp | fp | fp | fp | fp <;>
  rcases sh with sh | sh | sh | sh | sh <;>
  rcases hc with hc | hc <;>
  rcases hf with hf | hf | hf <;>
  rcases hp with hp | hp <;>
  rcases hs with hs | hs
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut16 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut24 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut32 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut16 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut24 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut32 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut16 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut24 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut32 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut16 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut24 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut32 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf

/-- Direct bridge: `JointCrossRows6418` + `H16Joint` failure implies `B6412TiltCapture.AffinePass`! -/
theorem affine_pass_H40_of_joint_cross_6418 (q : ℕ) (hq : q = 1 ∨ q = 2)
    (x : ℕ→ℚ) (z : JointCrossRows6418 x) (t n₀ n₁ n₃ E tau : ℤ)
    (e1 : x 1 = t) (e4 : x 4 = n₀) (e5 : x 5 = n₁) (e6 : x 6 = n₃) (e7 : x 7 = E) (e23 : x 23 = tau)
    (fp : H16JntPF x) (hc : CompanionUpper x) (hf : FourthUpper x) (hp : PolarUpper x) (hs : SecondPlaneUpper x) :
    B6412TiltCapture.AffinePass q t n₀ n₁ n₃ E 0 tau := by
  by_contra hno
  have hc0eq := B6412TiltCapture.raw_margin_eq_corner q hq 0 t n₀ n₁ n₃ E 0 tau
  have hc1eq := B6412TiltCapture.raw_margin_eq_corner q hq 1 t n₀ n₁ n₃ E 0 tau
  have hc2eq := B6412TiltCapture.raw_margin_eq_corner q hq 2 t n₀ n₁ n₃ E 0 tau
  change B6412TiltCapture.rawMargin q (5*q) 0 t n₀ n₁ n₃ E 0 tau = _ at hc0eq
  change B6412TiltCapture.rawMargin q (40*q) 0 t n₀ n₁ n₃ E 0 tau = _ at hc1eq
  change B6412TiltCapture.rawMargin q (40*q) (35*q) t n₀ n₁ n₃ E 0 tau = _ at hc2eq
  unfold B6412TiltCapture.AffinePass at hno
  rw [hc0eq, hc1eq, hc2eq] at hno
  push_neg at hno
  rcases hq with rfl | rfl
  · apply exclude_joint_cross_q1_6418 x z fp ?_ hc hf hp hs
    by_contra hok; unfold PTFS_FailQ1 at hok; push_neg at hok
    obtain ⟨r0, r1, c0, c1, c2⟩ := hok
    unfold PTFS_R0 at r0; unfold PTFS_R1 at r1; unfold PTFS_Q1C0 at c0; unfold PTFS_Q1C1 at c1; unfold PTFS_Q1C2 at c2
    rw [e1, e4, e5, e7, e23] at r0 r1
    rw [e1, e4, e5, e6, e7, e23] at c0 c1 c2
    have hr0 : 1048575 * (6014 + 720) + 720 * tau ≤ B6412TiltCapture.affineWeight t n₀ n₁ E 0 := by
      unfold B6412TiltCapture.affineWeight
      exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r0])
    have hr1 : 1048575 * (6014 + 720 - 5) + 719 * tau ≤ B6412TiltCapture.affineWeight t n₀ n₁ E 0 - (t + 5242874) := by
      unfold B6412TiltCapture.affineWeight
      exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r1])
    have hc0 : 0 < B6412TiltCapture.cornerScale 1 0 * B6412TiltCapture.encodedCorner 1 0 t n₀ n₁ n₃ E 0 tau := by
      apply (Int.cast_pos (R := ℚ)).mp; norm_num [B6412TiltCapture.cornerScale, B6412TiltCapture.encodedCorner]; push_cast; linarith only [c0]
    have hc1 : 0 < B6412TiltCapture.cornerScale 1 1 * B6412TiltCapture.encodedCorner 1 1 t n₀ n₁ n₃ E 0 tau := by
      apply (Int.cast_pos (R := ℚ)).mp; norm_num [B6412TiltCapture.cornerScale, B6412TiltCapture.encodedCorner]; push_cast; linarith only [c1]
    have hc2 : 0 < B6412TiltCapture.cornerScale 1 2 * B6412TiltCapture.encodedCorner 1 2 t n₀ n₁ n₃ E 0 tau := by
      apply (Int.cast_pos (R := ℚ)).mp; norm_num [B6412TiltCapture.cornerScale, B6412TiltCapture.encodedCorner]; push_cast; linarith only [c2]
    have hle := hno hr0 hr1 hc0 hc1; omega
  · apply exclude_joint_cross_q2_6418 x z fp ?_ hc hf hp hs
    by_contra hok; unfold PTFS_FailQ2 at hok; push_neg at hok
    obtain ⟨r0, r1, c0, c1, c2⟩ := hok
    unfold PTFS_R0 at r0; unfold PTFS_R1 at r1; unfold PTFS_Q2C0 at c0; unfold PTFS_Q2C1 at c1; unfold PTFS_Q2C2 at c2
    rw [e1, e4, e5, e7, e23] at r0 r1
    rw [e1, e4, e5, e6, e7, e23] at c0 c1 c2
    have hr0 : 1048575 * (6014 + 720) + 720 * tau ≤ B6412TiltCapture.affineWeight t n₀ n₁ E 0 := by
      unfold B6412TiltCapture.affineWeight
      exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r0])
    have hr1 : 1048575 * (6014 + 720 - 5) + 719 * tau ≤ B6412TiltCapture.affineWeight t n₀ n₁ E 0 - (t + 5242874) := by
      unfold B6412TiltCapture.affineWeight
      exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r1])
    have hc0 : 0 < B6412TiltCapture.cornerScale 2 0 * B6412TiltCapture.encodedCorner 2 0 t n₀ n₁ n₃ E 0 tau := by
      apply (Int.cast_pos (R := ℚ)).mp; norm_num [B6412TiltCapture.cornerScale, B6412TiltCapture.encodedCorner]; push_cast; linarith only [c0]
    have hc1 : 0 < B6412TiltCapture.cornerScale 2 1 * B6412TiltCapture.encodedCorner 2 1 t n₀ n₁ n₃ E 0 tau := by
      apply (Int.cast_pos (R := ℚ)).mp; norm_num [B6412TiltCapture.cornerScale, B6412TiltCapture.encodedCorner]; push_cast; linarith only [c1]
    have hc2 : 0 < B6412TiltCapture.cornerScale 2 2 * B6412TiltCapture.encodedCorner 2 2 t n₀ n₁ n₃ E 0 tau := by
      apply (Int.cast_pos (R := ℚ)).mp; norm_num [B6412TiltCapture.cornerScale, B6412TiltCapture.encodedCorner]; push_cast; linarith only [c2]
    have hle := hno hr0 hr1 hc0 hc1; omega

end ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6418Wall2Cuts

import ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6419PTH16Ext
import ProximityPrize.SubmissionBinaryLower.H16JointFailure6412
import ProximityPrize.SubmissionBinaryLower.BandTiltPayment6412

set_option Elab.async false
set_option linter.unusedVariables false

/-! # `64.19` Wall #2 Breaker: Unconditional `C8 JointCross` Closure (`0/720` for `q=1,2`!)
Reuses `B6412TiltCapture` (`base=2048, step=240 (d=120), s=720, reg=276, excDepth=120, d_tail=2, J=5950, T₁=52M`,
allowance `122.11e15 * q ≤ 129e15 * q`, ZERO duplicated payer code!)
to UNCONDITIONALLY close `64.19 C8 JointCross` (`720/720` for `q=1` and `720/720` for `q=2`)
at `A = 1481386`, `charge ≤ 75001`, `WF ≥ 5397001`, `G ≤ 34,999`, `plane < 423870`! -/

namespace ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6419Wall2Cuts

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

def JntR1 (x : ℕ→ℚ) : Prop := (119597141:ℚ) + (-530:ℚ)*x 4 + (-530:ℚ)*x 5 + (8670:ℚ)*x 6 + (-530:ℚ)*x 7 < 0
def JntR2 (x : ℕ→ℚ) : Prop := (124840016:ℚ) + (-1:ℚ)*x 2 + (-530:ℚ)*x 4 + (-530:ℚ)*x 5 + (8670:ℚ)*x 6 + (-530:ℚ)*x 7 < 0
def JntQ1Lo (x : ℕ→ℚ) : Prop := (-487715077428168532287908:ℚ) + (88304223979118428:ℚ)*x 2 + (238496627449020328:ℚ)*x 4 + (119243812969004420:ℚ)*x 5 + (-97679404261460316:ℚ)*x 6 + (420835390140:ℚ)*x 7 ≤ 0
def JntQ1Hi (x : ℕ→ℚ) : Prop := (-487708102580911463937404:ℚ) + (88304209593596821:ℚ)*x 2 + (238497361990033830:ℚ)*x 4 + (119244566937144510:ℚ)*x 5 + (-97651852053555444:ℚ)*x 6 + (1194229121820:ℚ)*x 7 ≤ 0
def JntQ2Lo (x : ℕ→ℚ) : Prop := (-975430154069684481849540:ℚ) + (176608447815805949:ℚ)*x 2 + (476993254513360278:ℚ)*x 4 + (238487625745676250:ℚ)*x 5 + (-195358808365370040:ℚ)*x 6 + (841670780280:ℚ)*x 7 ≤ 0
def JntQ2Hi (x : ℕ→ℚ) : Prop := (-975416204375170345148532:ℚ) + (176608419044762735:ℚ)*x 2 + (476994723595387282:ℚ)*x 4 + (238489133681956430:ℚ)*x 5 + (-195303703949560296:ℚ)*x 6 + (2388458243640:ℚ)*x 7 ≤ 0
def H16JntPF (x : ℕ→ℚ) : Prop := JntR1 x ∨ JntR2 x ∨ JntQ1Lo x ∨ JntQ1Hi x ∨ JntQ2Lo x ∨ JntQ2Hi x

theorem H16Jnt_pf_of_not_encoded {x : ℕ→ℚ} {wf n₀ n₁ n₃ e : ℤ}
    (hw : x 2 = wf) (h4 : x 4 = n₀) (h5 : x 5 = n₁) (h6 : x 6 = n₃) (h7 : x 7 = e)
    (no : ¬ B6412JointH16Total.EncodedPass wf n₀ n₁ n₃ e) : H16JntPF x := by
  by_contra h; apply no; unfold H16JntPF at h; push Not at h
  obtain ⟨h1, h2, h3, h4', h5', h6'⟩ := h
  unfold JntR1 at h1; unfold JntR2 at h2; unfold JntQ1Lo at h3; unfold JntQ1Hi at h4'; unfold JntQ2Lo at h5'; unfold JntQ2Hi at h6'
  rw [h4, h5, h6, h7] at h1; rw [hw, h4, h5, h6, h7] at h2 h3 h4' h5' h6'
  have hr1 : (0 : ℚ) ≤ ((119597141 - 530 * (n₀ + n₁ + e) + 8670 * n₃ : ℤ) : ℚ) := by push_cast; linarith only [h1]
  have hr2 : (0 : ℚ) ≤ ((124840016 - wf - 530 * (n₀ + n₁ + e) + 8670 * n₃ : ℤ) : ℚ) := by push_cast; linarith only [h2]
  refine ⟨by exact_mod_cast hr1, by exact_mod_cast hr2, ?_⟩
  intro q hq upper; apply (Int.cast_pos (R := ℚ)).mp
  rcases hq with rfl | rfl <;> cases upper <;> norm_num [B6412JointH16Total.encodedMargin] <;> push_cast <;>
    linarith only [h3, h4', h5', h6']

def JC0 (x : ℕ→ℚ) : Prop := 0 ≤ x 4
def JC1 (x : ℕ→ℚ) : Prop := 0 ≤ x 5
def JC2 (x : ℕ→ℚ) : Prop := 0 ≤ x 6
def JC3 (x : ℕ→ℚ) : Prop := 0 ≤ x 7
def JC4 (x : ℕ→ℚ) : Prop := x 7 + 3 * x 6 ≤ 75001
def JC5 (x : ℕ→ℚ) : Prop := x 2 = x 1 + 5242874
def JC6 (x : ℕ→ℚ) : Prop := x 3 = x 4 + x 5
def JC7 (x : ℕ→ℚ) : Prop := x 1 + 2 * x 3 < 423870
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
def JC19 (x : ℕ→ℚ) : Prop := 3 * x 1 + 4 * x 3 ≤ 1048575
def JC20 (x : ℕ→ℚ) : Prop := 5397001 ≤ x 2
def JC21 (x : ℕ→ℚ) : Prop := 3 * x 23 ≤ x 1 + 2 * (x 4 + x 5 + x 6 + x 7 + 34999)
def JCC1 (x : ℕ→ℚ) : Prop := x 11 ≤ x 13 + x 1 - 4
def JCC2 (x : ℕ→ℚ) : Prop := x 11 ≤ 2 * x 13 + 2 * x 12 - 2
def JCF1 (x : ℕ→ℚ) : Prop := 4 * x 21 ≤ x 1 - x 8 - 4
def JCF2 (x : ℕ→ℚ) : Prop := 4 * x 21 ≤ 4 * x 12 - 4
def JCF3 (x : ℕ→ℚ) : Prop := 4 * x 21 ≤ x 9 - x 8 + 2 * x 12 - 2
def JCP1 (x : ℕ→ℚ) : Prop := x 11 ≤ x 10
def JCP2 (x : ℕ→ℚ) : Prop := x 11 ≤ 2 * x 8 + 4 * x 14
def JCS1 (x : ℕ→ℚ) : Prop := x 8 + x 14 + x 20 - x 15 - x 16 ≤ x 1 / 2 - 1
def JCS2 (x : ℕ→ℚ) : Prop := x 8 + x 14 + x 20 - x 15 - x 16 ≤ (x 8 + x 1 - x 13) / 2 - x 12 / 4 - 7 / 4
def PTFS_R0 (x : ℕ→ℚ) : Prop := (296388909:ℚ) + (-240:ℚ)*x 1 + (-552:ℚ)*x 4 + (-552:ℚ)*x 5 + (-312:ℚ)*x 7 + (-720:ℚ)*x 23 < 0
def PTFS_R1 (x : ℕ→ℚ) : Prop := (296388910:ℚ) + (-241:ℚ)*x 1 + (-552:ℚ)*x 4 + (-552:ℚ)*x 5 + (-312:ℚ)*x 7 + (-719:ℚ)*x 23 < 0
def PTFS_Q1C0 (x : ℕ→ℚ) : Prop := (-28951555206204019264:ℚ) + (112305385391928:ℚ)*x 1 + (366443167631600:ℚ)*x 4 + (153227931269424:ℚ)*x 5 + (-54777026786404:ℚ)*x 6 + (8174588556244:ℚ)*x 7 + (-13476795681360:ℚ)*x 23 ≤ 0
def PTFS_Q1C1 (x : ℕ→ℚ) : Prop := (-28941441916067854174:ℚ) + (112269293148783:ℚ)*x 1 + (366345868446470:ℚ)*x 4 + (153184721892934:ℚ)*x 5 + (-54695971720144:ℚ)*x 6 + (8138509300864:ℚ)*x 7 + (-13478968433760:ℚ)*x 23 ≤ 0
def PTFS_Q1C2 (x : ℕ→ℚ) : Prop := (-28948692076048955974:ℚ) + (112269297676383:ℚ)*x 1 + (366350876190470:ℚ)*x 4 + (153189729636934:ℚ)*x 5 + (-54695971720144:ℚ)*x 6 + (8141339764864:ℚ)*x 7 + (-13474613856960:ℚ)*x 23 ≤ 0
def PTFS_Q2C0 (x : ℕ→ℚ) : Prop := (-57903109856448263882:ℚ) + (224610768623949:ℚ)*x 1 + (732886328215870:ℚ)*x 4 + (306455859592142:ℚ)*x 5 + (-109554052519148:ℚ)*x 6 + (16349176955288:ℚ)*x 7 + (-26953591103520:ℚ)*x 23 ≤ 0
def PTFS_Q2C1 (x : ℕ→ℚ) : Prop := (-57882883276175933702:ℚ) + (224538584137659:ℚ)*x 1 + (732691729845610:ℚ)*x 4 + (306369440839162:ℚ)*x 5 + (-109391942386628:ℚ)*x 6 + (16277018444528:ℚ)*x 7 + (-26957936608320:ℚ)*x 23 ≤ 0
def PTFS_Q2C2 (x : ℕ→ℚ) : Prop := (-57897383596138137302:ℚ) + (224538593192859:ℚ)*x 1 + (732701745333610:ℚ)*x 4 + (306379456327162:ℚ)*x 5 + (-109391942386628:ℚ)*x 6 + (16282679372528:ℚ)*x 7 + (-26949227454720:ℚ)*x 23 ≤ 0
def PTFS_FailQ1 (x : ℕ→ℚ) : Prop := PTFS_R0 x ∨ PTFS_R1 x ∨ PTFS_Q1C0 x ∨ PTFS_Q1C1 x ∨ PTFS_Q1C2 x
def PTFS_FailQ2 (x : ℕ→ℚ) : Prop := PTFS_R0 x ∨ PTFS_R1 x ∨ PTFS_Q2C0 x ∨ PTFS_Q2C1 x ∨ PTFS_Q2C2 x

structure JointCrossRows6419 (x : ℕ→ℚ) : Prop where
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
  jc19 : JC19 x
  jc20 : JC20 x
  jc21 : JC21 x

def CompanionUpper (x : ℕ→ℚ) : Prop := JCC1 x ∨ JCC2 x
def FourthUpper (x : ℕ→ℚ) : Prop := JCF1 x ∨ JCF2 x ∨ JCF3 x
def PolarUpper (x : ℕ→ℚ) : Prop := JCP1 x ∨ JCP2 x
def SecondPlaneUpper (x : ℕ→ℚ) : Prop := JCS1 x ∨ JCS2 x

-- q=1 cuts (32 unique minimal IIS cuts across 720 branches)
private theorem jcQ1_cut0 (x : ℕ→ℚ) (h0 : PTFS_R0 x) (h1 : JC2 x) (h2 : JC20 x) (h3 : JC21 x) (h4 : JC4 x) (h5 : JC5 x) (h6 : JC6 x) (h7 : JC7 x) : False := by unfold PTFS_R0 at h0; unfold JC2 at h1; unfold JC20 at h2; unfold JC21 at h3; unfold JC4 at h4; unfold JC5 at h5; unfold JC6 at h6; unfold JC7 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut1 (x : ℕ→ℚ) (h0 : PTFS_R1 x) (h1 : JC2 x) (h2 : JC20 x) (h3 : JC21 x) (h4 : JC4 x) (h5 : JC5 x) (h6 : JC6 x) (h7 : JC7 x) : False := by unfold PTFS_R1 at h0; unfold JC2 at h1; unfold JC20 at h2; unfold JC21 at h3; unfold JC4 at h4; unfold JC5 at h5; unfold JC6 at h6; unfold JC7 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut2 (x : ℕ→ℚ) (h0 : JntR1 x) (h1 : PTFS_Q1C0 x) (h2 : JC0 x) (h3 : JC2 x) (h4 : JC20 x) (h5 : JC21 x) (h6 : JC4 x) (h7 : JC5 x) : False := by unfold JntR1 at h0; unfold PTFS_Q1C0 at h1; unfold JC0 at h2; unfold JC2 at h3; unfold JC20 at h4; unfold JC21 at h5; unfold JC4 at h6; unfold JC5 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut3 (x : ℕ→ℚ) (h0 : JntR1 x) (h1 : PTFS_Q1C1 x) (h2 : JC0 x) (h3 : JC2 x) (h4 : JC20 x) (h5 : JC21 x) (h6 : JC4 x) (h7 : JC5 x) : False := by unfold JntR1 at h0; unfold PTFS_Q1C1 at h1; unfold JC0 at h2; unfold JC2 at h3; unfold JC20 at h4; unfold JC21 at h5; unfold JC4 at h6; unfold JC5 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut4 (x : ℕ→ℚ) (h0 : JntR1 x) (h1 : PTFS_Q1C2 x) (h2 : JC0 x) (h3 : JC2 x) (h4 : JC20 x) (h5 : JC21 x) (h6 : JC4 x) (h7 : JC5 x) : False := by unfold JntR1 at h0; unfold PTFS_Q1C2 at h1; unfold JC0 at h2; unfold JC2 at h3; unfold JC20 at h4; unfold JC21 at h5; unfold JC4 at h6; unfold JC5 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut5 (x : ℕ→ℚ) (h0 : JntR2 x) (h1 : PTFS_Q1C0 x) (h2 : JC0 x) (h3 : JC2 x) (h4 : JC20 x) (h5 : JC21 x) (h6 : JC4 x) (h7 : JC5 x) : False := by unfold JntR2 at h0; unfold PTFS_Q1C0 at h1; unfold JC0 at h2; unfold JC2 at h3; unfold JC20 at h4; unfold JC21 at h5; unfold JC4 at h6; unfold JC5 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut6 (x : ℕ→ℚ) (h0 : JntR2 x) (h1 : PTFS_Q1C1 x) (h2 : JC0 x) (h3 : JC2 x) (h4 : JC20 x) (h5 : JC21 x) (h6 : JC4 x) (h7 : JC5 x) : False := by unfold JntR2 at h0; unfold PTFS_Q1C1 at h1; unfold JC0 at h2; unfold JC2 at h3; unfold JC20 at h4; unfold JC21 at h5; unfold JC4 at h6; unfold JC5 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut7 (x : ℕ→ℚ) (h0 : JntR2 x) (h1 : PTFS_Q1C2 x) (h2 : JC0 x) (h3 : JC2 x) (h4 : JC20 x) (h5 : JC21 x) (h6 : JC4 x) (h7 : JC5 x) : False := by unfold JntR2 at h0; unfold PTFS_Q1C2 at h1; unfold JC0 at h2; unfold JC2 at h3; unfold JC20 at h4; unfold JC21 at h5; unfold JC4 at h6; unfold JC5 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut8 (x : ℕ→ℚ) (h0 : JCC1 x) (h1 : JCF1 x) (h2 : PTFS_Q1C0 x) (h3 : JC0 x) (h4 : JC1 x) (h5 : JC10 x) (h6 : JC11 x) (h7 : JC13 x) (h8 : JC14 x) (h9 : JC15 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) : False := by unfold JCC1 at h0; unfold JCF1 at h1; unfold PTFS_Q1C0 at h2; unfold JC0 at h3; unfold JC1 at h4; unfold JC10 at h5; unfold JC11 at h6; unfold JC13 at h7; unfold JC14 at h8; unfold JC15 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut9 (x : ℕ→ℚ) (h0 : JCC1 x) (h1 : JCF1 x) (h2 : PTFS_Q1C1 x) (h3 : JC0 x) (h4 : JC1 x) (h5 : JC10 x) (h6 : JC11 x) (h7 : JC13 x) (h8 : JC14 x) (h9 : JC15 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) : False := by unfold JCC1 at h0; unfold JCF1 at h1; unfold PTFS_Q1C1 at h2; unfold JC0 at h3; unfold JC1 at h4; unfold JC10 at h5; unfold JC11 at h6; unfold JC13 at h7; unfold JC14 at h8; unfold JC15 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut10 (x : ℕ→ℚ) (h0 : JCC1 x) (h1 : JCF1 x) (h2 : PTFS_Q1C2 x) (h3 : JC0 x) (h4 : JC1 x) (h5 : JC10 x) (h6 : JC11 x) (h7 : JC13 x) (h8 : JC14 x) (h9 : JC15 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) : False := by unfold JCC1 at h0; unfold JCF1 at h1; unfold PTFS_Q1C2 at h2; unfold JC0 at h3; unfold JC1 at h4; unfold JC10 at h5; unfold JC11 at h6; unfold JC13 at h7; unfold JC14 at h8; unfold JC15 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut11 (x : ℕ→ℚ) (h0 : JCC1 x) (h1 : JCF2 x) (h2 : PTFS_Q1C0 x) (h3 : JC0 x) (h4 : JC1 x) (h5 : JC10 x) (h6 : JC11 x) (h7 : JC13 x) (h8 : JC14 x) (h9 : JC15 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) : False := by unfold JCC1 at h0; unfold JCF2 at h1; unfold PTFS_Q1C0 at h2; unfold JC0 at h3; unfold JC1 at h4; unfold JC10 at h5; unfold JC11 at h6; unfold JC13 at h7; unfold JC14 at h8; unfold JC15 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut12 (x : ℕ→ℚ) (h0 : JCC1 x) (h1 : JCF2 x) (h2 : PTFS_Q1C1 x) (h3 : JC0 x) (h4 : JC1 x) (h5 : JC10 x) (h6 : JC11 x) (h7 : JC13 x) (h8 : JC14 x) (h9 : JC15 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) : False := by unfold JCC1 at h0; unfold JCF2 at h1; unfold PTFS_Q1C1 at h2; unfold JC0 at h3; unfold JC1 at h4; unfold JC10 at h5; unfold JC11 at h6; unfold JC13 at h7; unfold JC14 at h8; unfold JC15 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut13 (x : ℕ→ℚ) (h0 : JCC1 x) (h1 : JCF2 x) (h2 : PTFS_Q1C2 x) (h3 : JC0 x) (h4 : JC1 x) (h5 : JC10 x) (h6 : JC11 x) (h7 : JC13 x) (h8 : JC14 x) (h9 : JC15 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) : False := by unfold JCC1 at h0; unfold JCF2 at h1; unfold PTFS_Q1C2 at h2; unfold JC0 at h3; unfold JC1 at h4; unfold JC10 at h5; unfold JC11 at h6; unfold JC13 at h7; unfold JC14 at h8; unfold JC15 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut14 (x : ℕ→ℚ) (h0 : JCC1 x) (h1 : JCF3 x) (h2 : PTFS_Q1C0 x) (h3 : JC0 x) (h4 : JC1 x) (h5 : JC10 x) (h6 : JC11 x) (h7 : JC13 x) (h8 : JC14 x) (h9 : JC15 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) (h17 : JC9 x) : False := by unfold JCC1 at h0; unfold JCF3 at h1; unfold PTFS_Q1C0 at h2; unfold JC0 at h3; unfold JC1 at h4; unfold JC10 at h5; unfold JC11 at h6; unfold JC13 at h7; unfold JC14 at h8; unfold JC15 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; unfold JC9 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut15 (x : ℕ→ℚ) (h0 : JCC1 x) (h1 : JCF3 x) (h2 : PTFS_Q1C1 x) (h3 : JC0 x) (h4 : JC1 x) (h5 : JC10 x) (h6 : JC11 x) (h7 : JC13 x) (h8 : JC14 x) (h9 : JC15 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) (h17 : JC9 x) : False := by unfold JCC1 at h0; unfold JCF3 at h1; unfold PTFS_Q1C1 at h2; unfold JC0 at h3; unfold JC1 at h4; unfold JC10 at h5; unfold JC11 at h6; unfold JC13 at h7; unfold JC14 at h8; unfold JC15 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; unfold JC9 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut16 (x : ℕ→ℚ) (h0 : JCC1 x) (h1 : JCF3 x) (h2 : PTFS_Q1C2 x) (h3 : JC0 x) (h4 : JC1 x) (h5 : JC10 x) (h6 : JC11 x) (h7 : JC13 x) (h8 : JC14 x) (h9 : JC15 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) (h17 : JC9 x) : False := by unfold JCC1 at h0; unfold JCF3 at h1; unfold PTFS_Q1C2 at h2; unfold JC0 at h3; unfold JC1 at h4; unfold JC10 at h5; unfold JC11 at h6; unfold JC13 at h7; unfold JC14 at h8; unfold JC15 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; unfold JC9 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut17 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCF1 x) (h2 : JCP1 x) (h3 : PTFS_Q1C0 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JC2 x) (h14 : JC21 x) (h15 : JC4 x) (h16 : JC6 x) (h17 : JC8 x) : False := by unfold JCC2 at h0; unfold JCF1 at h1; unfold JCP1 at h2; unfold PTFS_Q1C0 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JC2 at h13; unfold JC21 at h14; unfold JC4 at h15; unfold JC6 at h16; unfold JC8 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut18 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCF1 x) (h2 : JCP1 x) (h3 : PTFS_Q1C1 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JC2 x) (h14 : JC21 x) (h15 : JC4 x) (h16 : JC6 x) (h17 : JC8 x) : False := by unfold JCC2 at h0; unfold JCF1 at h1; unfold JCP1 at h2; unfold PTFS_Q1C1 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JC2 at h13; unfold JC21 at h14; unfold JC4 at h15; unfold JC6 at h16; unfold JC8 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut19 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCF1 x) (h2 : JCP1 x) (h3 : PTFS_Q1C2 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JC2 x) (h14 : JC21 x) (h15 : JC4 x) (h16 : JC6 x) (h17 : JC8 x) : False := by unfold JCC2 at h0; unfold JCF1 at h1; unfold JCP1 at h2; unfold PTFS_Q1C2 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JC2 at h13; unfold JC21 at h14; unfold JC4 at h15; unfold JC6 at h16; unfold JC8 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut20 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCP2 x) (h2 : PTFS_Q1C0 x) (h3 : JCS1 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) : False := by unfold JCC2 at h0; unfold JCP2 at h1; unfold PTFS_Q1C0 at h2; unfold JCS1 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut21 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCP2 x) (h2 : PTFS_Q1C1 x) (h3 : JCS1 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) : False := by unfold JCC2 at h0; unfold JCP2 at h1; unfold PTFS_Q1C1 at h2; unfold JCS1 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut22 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCP2 x) (h2 : PTFS_Q1C2 x) (h3 : JCS1 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) : False := by unfold JCC2 at h0; unfold JCP2 at h1; unfold PTFS_Q1C2 at h2; unfold JCS1 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut23 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCP2 x) (h2 : PTFS_Q1C0 x) (h3 : JCS2 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) : False := by unfold JCC2 at h0; unfold JCP2 at h1; unfold PTFS_Q1C0 at h2; unfold JCS2 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut24 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCP2 x) (h2 : PTFS_Q1C1 x) (h3 : JCS2 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) : False := by unfold JCC2 at h0; unfold JCP2 at h1; unfold PTFS_Q1C1 at h2; unfold JCS2 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut25 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCP2 x) (h2 : PTFS_Q1C2 x) (h3 : JCS2 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) : False := by unfold JCC2 at h0; unfold JCP2 at h1; unfold PTFS_Q1C2 at h2; unfold JCS2 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut26 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCF2 x) (h2 : JCP1 x) (h3 : PTFS_Q1C0 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JC2 x) (h14 : JC21 x) (h15 : JC4 x) (h16 : JC6 x) (h17 : JC8 x) : False := by unfold JCC2 at h0; unfold JCF2 at h1; unfold JCP1 at h2; unfold PTFS_Q1C0 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JC2 at h13; unfold JC21 at h14; unfold JC4 at h15; unfold JC6 at h16; unfold JC8 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut27 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCF2 x) (h2 : JCP1 x) (h3 : PTFS_Q1C1 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JC2 x) (h14 : JC21 x) (h15 : JC4 x) (h16 : JC6 x) (h17 : JC8 x) : False := by unfold JCC2 at h0; unfold JCF2 at h1; unfold JCP1 at h2; unfold PTFS_Q1C1 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JC2 at h13; unfold JC21 at h14; unfold JC4 at h15; unfold JC6 at h16; unfold JC8 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut28 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCF2 x) (h2 : JCP1 x) (h3 : PTFS_Q1C2 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JC2 x) (h14 : JC21 x) (h15 : JC4 x) (h16 : JC6 x) (h17 : JC8 x) : False := by unfold JCC2 at h0; unfold JCF2 at h1; unfold JCP1 at h2; unfold PTFS_Q1C2 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JC2 at h13; unfold JC21 at h14; unfold JC4 at h15; unfold JC6 at h16; unfold JC8 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut29 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCF3 x) (h2 : JCP1 x) (h3 : PTFS_Q1C0 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JC2 x) (h14 : JC21 x) (h15 : JC4 x) (h16 : JC6 x) (h17 : JC8 x) (h18 : JC9 x) : False := by unfold JCC2 at h0; unfold JCF3 at h1; unfold JCP1 at h2; unfold PTFS_Q1C0 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JC2 at h13; unfold JC21 at h14; unfold JC4 at h15; unfold JC6 at h16; unfold JC8 at h17; unfold JC9 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem jcQ1_cut30 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCF3 x) (h2 : JCP1 x) (h3 : PTFS_Q1C1 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JC2 x) (h14 : JC21 x) (h15 : JC4 x) (h16 : JC6 x) (h17 : JC8 x) (h18 : JC9 x) : False := by unfold JCC2 at h0; unfold JCF3 at h1; unfold JCP1 at h2; unfold PTFS_Q1C1 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JC2 at h13; unfold JC21 at h14; unfold JC4 at h15; unfold JC6 at h16; unfold JC8 at h17; unfold JC9 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem jcQ1_cut31 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCF3 x) (h2 : JCP1 x) (h3 : PTFS_Q1C2 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JC2 x) (h14 : JC21 x) (h15 : JC4 x) (h16 : JC6 x) (h17 : JC8 x) (h18 : JC9 x) : False := by unfold JCC2 at h0; unfold JCF3 at h1; unfold JCP1 at h2; unfold PTFS_Q1C2 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JC2 at h13; unfold JC21 at h14; unfold JC4 at h15; unfold JC6 at h16; unfold JC8 at h17; unfold JC9 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]

theorem exclude_joint_cross_q1_6419 (x : ℕ→ℚ) (z : JointCrossRows6419 x)
    (hj : H16JntPF x) (hpt : PTFS_FailQ1 x)
    (hc : CompanionUpper x) (hf : FourthUpper x) (hp : PolarUpper x) (hs : SecondPlaneUpper x) : False := by
  rcases hc with hc | hc <;> rcases hf with hf | hf | hf <;> rcases hp with hp | hp <;> rcases hs with hs | hs <;>
    rcases hj with hj | hj | hj | hj | hj | hj <;> rcases hpt with hpt | hpt | hpt | hpt | hpt
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut17 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut18 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut19 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut17 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut18 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut19 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut17 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut18 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut19 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut17 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut18 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut19 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut17 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut18 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut19 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut17 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut18 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut19 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut17 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut18 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut19 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut17 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut18 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut19 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut20 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut21 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut22 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut20 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut21 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut22 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut20 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut21 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut22 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut20 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut21 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut22 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut23 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut24 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut25 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut23 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut24 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut25 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut23 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut24 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut25 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut23 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut24 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut25 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut26 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut27 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut28 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut26 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut27 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut28 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut26 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut27 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut28 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut26 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut27 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut28 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut26 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut27 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut28 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut26 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut27 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut28 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut26 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut27 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut28 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut26 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut27 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut28 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut20 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut21 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut22 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut20 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut21 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut22 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut20 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut21 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut22 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut20 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut21 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut22 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut23 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut24 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut25 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut23 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut24 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut25 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut23 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut24 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut25 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut23 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut24 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut25 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut29 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut30 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut31 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut29 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut30 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut31 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut29 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut30 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut31 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut29 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut30 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut31 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut29 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut30 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut31 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut29 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut30 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut31 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut29 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut30 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut31 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut29 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut30 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut31 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut20 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut21 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut22 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut20 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut21 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut22 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut20 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut21 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut22 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut20 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut21 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut22 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut23 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut24 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut25 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut23 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut24 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut25 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut23 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut24 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut25 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ1_cut23 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut24 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ1_cut25 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8

-- q=2 cuts (32 unique minimal IIS cuts across 720 branches)
private theorem jcQ2_cut0 (x : ℕ→ℚ) (h0 : PTFS_R0 x) (h1 : JC2 x) (h2 : JC20 x) (h3 : JC21 x) (h4 : JC4 x) (h5 : JC5 x) (h6 : JC6 x) (h7 : JC7 x) : False := by unfold PTFS_R0 at h0; unfold JC2 at h1; unfold JC20 at h2; unfold JC21 at h3; unfold JC4 at h4; unfold JC5 at h5; unfold JC6 at h6; unfold JC7 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut1 (x : ℕ→ℚ) (h0 : PTFS_R1 x) (h1 : JC2 x) (h2 : JC20 x) (h3 : JC21 x) (h4 : JC4 x) (h5 : JC5 x) (h6 : JC6 x) (h7 : JC7 x) : False := by unfold PTFS_R1 at h0; unfold JC2 at h1; unfold JC20 at h2; unfold JC21 at h3; unfold JC4 at h4; unfold JC5 at h5; unfold JC6 at h6; unfold JC7 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut2 (x : ℕ→ℚ) (h0 : JntR1 x) (h1 : PTFS_Q2C0 x) (h2 : JC0 x) (h3 : JC2 x) (h4 : JC20 x) (h5 : JC21 x) (h6 : JC4 x) (h7 : JC5 x) : False := by unfold JntR1 at h0; unfold PTFS_Q2C0 at h1; unfold JC0 at h2; unfold JC2 at h3; unfold JC20 at h4; unfold JC21 at h5; unfold JC4 at h6; unfold JC5 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut3 (x : ℕ→ℚ) (h0 : JntR1 x) (h1 : PTFS_Q2C1 x) (h2 : JC0 x) (h3 : JC2 x) (h4 : JC20 x) (h5 : JC21 x) (h6 : JC4 x) (h7 : JC5 x) : False := by unfold JntR1 at h0; unfold PTFS_Q2C1 at h1; unfold JC0 at h2; unfold JC2 at h3; unfold JC20 at h4; unfold JC21 at h5; unfold JC4 at h6; unfold JC5 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut4 (x : ℕ→ℚ) (h0 : JntR1 x) (h1 : PTFS_Q2C2 x) (h2 : JC0 x) (h3 : JC2 x) (h4 : JC20 x) (h5 : JC21 x) (h6 : JC4 x) (h7 : JC5 x) : False := by unfold JntR1 at h0; unfold PTFS_Q2C2 at h1; unfold JC0 at h2; unfold JC2 at h3; unfold JC20 at h4; unfold JC21 at h5; unfold JC4 at h6; unfold JC5 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut5 (x : ℕ→ℚ) (h0 : JntR2 x) (h1 : PTFS_Q2C0 x) (h2 : JC0 x) (h3 : JC2 x) (h4 : JC20 x) (h5 : JC21 x) (h6 : JC4 x) (h7 : JC5 x) : False := by unfold JntR2 at h0; unfold PTFS_Q2C0 at h1; unfold JC0 at h2; unfold JC2 at h3; unfold JC20 at h4; unfold JC21 at h5; unfold JC4 at h6; unfold JC5 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut6 (x : ℕ→ℚ) (h0 : JntR2 x) (h1 : PTFS_Q2C1 x) (h2 : JC0 x) (h3 : JC2 x) (h4 : JC20 x) (h5 : JC21 x) (h6 : JC4 x) (h7 : JC5 x) : False := by unfold JntR2 at h0; unfold PTFS_Q2C1 at h1; unfold JC0 at h2; unfold JC2 at h3; unfold JC20 at h4; unfold JC21 at h5; unfold JC4 at h6; unfold JC5 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut7 (x : ℕ→ℚ) (h0 : JntR2 x) (h1 : PTFS_Q2C2 x) (h2 : JC0 x) (h3 : JC2 x) (h4 : JC20 x) (h5 : JC21 x) (h6 : JC4 x) (h7 : JC5 x) : False := by unfold JntR2 at h0; unfold PTFS_Q2C2 at h1; unfold JC0 at h2; unfold JC2 at h3; unfold JC20 at h4; unfold JC21 at h5; unfold JC4 at h6; unfold JC5 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut8 (x : ℕ→ℚ) (h0 : JCC1 x) (h1 : JCF1 x) (h2 : PTFS_Q2C0 x) (h3 : JC0 x) (h4 : JC1 x) (h5 : JC10 x) (h6 : JC11 x) (h7 : JC13 x) (h8 : JC14 x) (h9 : JC15 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) : False := by unfold JCC1 at h0; unfold JCF1 at h1; unfold PTFS_Q2C0 at h2; unfold JC0 at h3; unfold JC1 at h4; unfold JC10 at h5; unfold JC11 at h6; unfold JC13 at h7; unfold JC14 at h8; unfold JC15 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut9 (x : ℕ→ℚ) (h0 : JCC1 x) (h1 : JCF1 x) (h2 : PTFS_Q2C1 x) (h3 : JC0 x) (h4 : JC1 x) (h5 : JC10 x) (h6 : JC11 x) (h7 : JC13 x) (h8 : JC14 x) (h9 : JC15 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) : False := by unfold JCC1 at h0; unfold JCF1 at h1; unfold PTFS_Q2C1 at h2; unfold JC0 at h3; unfold JC1 at h4; unfold JC10 at h5; unfold JC11 at h6; unfold JC13 at h7; unfold JC14 at h8; unfold JC15 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut10 (x : ℕ→ℚ) (h0 : JCC1 x) (h1 : JCF1 x) (h2 : PTFS_Q2C2 x) (h3 : JC0 x) (h4 : JC1 x) (h5 : JC10 x) (h6 : JC11 x) (h7 : JC13 x) (h8 : JC14 x) (h9 : JC15 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) : False := by unfold JCC1 at h0; unfold JCF1 at h1; unfold PTFS_Q2C2 at h2; unfold JC0 at h3; unfold JC1 at h4; unfold JC10 at h5; unfold JC11 at h6; unfold JC13 at h7; unfold JC14 at h8; unfold JC15 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut11 (x : ℕ→ℚ) (h0 : JCC1 x) (h1 : JCF2 x) (h2 : PTFS_Q2C0 x) (h3 : JC0 x) (h4 : JC1 x) (h5 : JC10 x) (h6 : JC11 x) (h7 : JC13 x) (h8 : JC14 x) (h9 : JC15 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) : False := by unfold JCC1 at h0; unfold JCF2 at h1; unfold PTFS_Q2C0 at h2; unfold JC0 at h3; unfold JC1 at h4; unfold JC10 at h5; unfold JC11 at h6; unfold JC13 at h7; unfold JC14 at h8; unfold JC15 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut12 (x : ℕ→ℚ) (h0 : JCC1 x) (h1 : JCF2 x) (h2 : PTFS_Q2C1 x) (h3 : JC0 x) (h4 : JC1 x) (h5 : JC10 x) (h6 : JC11 x) (h7 : JC13 x) (h8 : JC14 x) (h9 : JC15 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) : False := by unfold JCC1 at h0; unfold JCF2 at h1; unfold PTFS_Q2C1 at h2; unfold JC0 at h3; unfold JC1 at h4; unfold JC10 at h5; unfold JC11 at h6; unfold JC13 at h7; unfold JC14 at h8; unfold JC15 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut13 (x : ℕ→ℚ) (h0 : JCC1 x) (h1 : JCF2 x) (h2 : PTFS_Q2C2 x) (h3 : JC0 x) (h4 : JC1 x) (h5 : JC10 x) (h6 : JC11 x) (h7 : JC13 x) (h8 : JC14 x) (h9 : JC15 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) : False := by unfold JCC1 at h0; unfold JCF2 at h1; unfold PTFS_Q2C2 at h2; unfold JC0 at h3; unfold JC1 at h4; unfold JC10 at h5; unfold JC11 at h6; unfold JC13 at h7; unfold JC14 at h8; unfold JC15 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut14 (x : ℕ→ℚ) (h0 : JCC1 x) (h1 : JCF3 x) (h2 : PTFS_Q2C0 x) (h3 : JC0 x) (h4 : JC1 x) (h5 : JC10 x) (h6 : JC11 x) (h7 : JC13 x) (h8 : JC14 x) (h9 : JC15 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) (h17 : JC9 x) : False := by unfold JCC1 at h0; unfold JCF3 at h1; unfold PTFS_Q2C0 at h2; unfold JC0 at h3; unfold JC1 at h4; unfold JC10 at h5; unfold JC11 at h6; unfold JC13 at h7; unfold JC14 at h8; unfold JC15 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; unfold JC9 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut15 (x : ℕ→ℚ) (h0 : JCC1 x) (h1 : JCF3 x) (h2 : PTFS_Q2C1 x) (h3 : JC0 x) (h4 : JC1 x) (h5 : JC10 x) (h6 : JC11 x) (h7 : JC13 x) (h8 : JC14 x) (h9 : JC15 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) (h17 : JC9 x) : False := by unfold JCC1 at h0; unfold JCF3 at h1; unfold PTFS_Q2C1 at h2; unfold JC0 at h3; unfold JC1 at h4; unfold JC10 at h5; unfold JC11 at h6; unfold JC13 at h7; unfold JC14 at h8; unfold JC15 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; unfold JC9 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut16 (x : ℕ→ℚ) (h0 : JCC1 x) (h1 : JCF3 x) (h2 : PTFS_Q2C2 x) (h3 : JC0 x) (h4 : JC1 x) (h5 : JC10 x) (h6 : JC11 x) (h7 : JC13 x) (h8 : JC14 x) (h9 : JC15 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) (h17 : JC9 x) : False := by unfold JCC1 at h0; unfold JCF3 at h1; unfold PTFS_Q2C2 at h2; unfold JC0 at h3; unfold JC1 at h4; unfold JC10 at h5; unfold JC11 at h6; unfold JC13 at h7; unfold JC14 at h8; unfold JC15 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; unfold JC9 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut17 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCF1 x) (h2 : JCP1 x) (h3 : PTFS_Q2C0 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JC2 x) (h14 : JC21 x) (h15 : JC4 x) (h16 : JC6 x) (h17 : JC8 x) : False := by unfold JCC2 at h0; unfold JCF1 at h1; unfold JCP1 at h2; unfold PTFS_Q2C0 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JC2 at h13; unfold JC21 at h14; unfold JC4 at h15; unfold JC6 at h16; unfold JC8 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut18 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCF1 x) (h2 : JCP1 x) (h3 : PTFS_Q2C1 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JC2 x) (h14 : JC21 x) (h15 : JC4 x) (h16 : JC6 x) (h17 : JC8 x) : False := by unfold JCC2 at h0; unfold JCF1 at h1; unfold JCP1 at h2; unfold PTFS_Q2C1 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JC2 at h13; unfold JC21 at h14; unfold JC4 at h15; unfold JC6 at h16; unfold JC8 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut19 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCF1 x) (h2 : JCP1 x) (h3 : PTFS_Q2C2 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JC2 x) (h14 : JC21 x) (h15 : JC4 x) (h16 : JC6 x) (h17 : JC8 x) : False := by unfold JCC2 at h0; unfold JCF1 at h1; unfold JCP1 at h2; unfold PTFS_Q2C2 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JC2 at h13; unfold JC21 at h14; unfold JC4 at h15; unfold JC6 at h16; unfold JC8 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut20 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCP2 x) (h2 : PTFS_Q2C0 x) (h3 : JCS1 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) : False := by unfold JCC2 at h0; unfold JCP2 at h1; unfold PTFS_Q2C0 at h2; unfold JCS1 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut21 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCP2 x) (h2 : PTFS_Q2C1 x) (h3 : JCS1 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) : False := by unfold JCC2 at h0; unfold JCP2 at h1; unfold PTFS_Q2C1 at h2; unfold JCS1 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut22 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCP2 x) (h2 : PTFS_Q2C2 x) (h3 : JCS1 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) : False := by unfold JCC2 at h0; unfold JCP2 at h1; unfold PTFS_Q2C2 at h2; unfold JCS1 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut23 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCP2 x) (h2 : PTFS_Q2C0 x) (h3 : JCS2 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) : False := by unfold JCC2 at h0; unfold JCP2 at h1; unfold PTFS_Q2C0 at h2; unfold JCS2 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut24 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCP2 x) (h2 : PTFS_Q2C1 x) (h3 : JCS2 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) : False := by unfold JCC2 at h0; unfold JCP2 at h1; unfold PTFS_Q2C1 at h2; unfold JCS2 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut25 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCP2 x) (h2 : PTFS_Q2C2 x) (h3 : JCS2 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JC2 x) (h13 : JC21 x) (h14 : JC4 x) (h15 : JC6 x) (h16 : JC8 x) : False := by unfold JCC2 at h0; unfold JCP2 at h1; unfold PTFS_Q2C2 at h2; unfold JCS2 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JC2 at h12; unfold JC21 at h13; unfold JC4 at h14; unfold JC6 at h15; unfold JC8 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut26 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCF2 x) (h2 : JCP1 x) (h3 : PTFS_Q2C0 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JC2 x) (h14 : JC21 x) (h15 : JC4 x) (h16 : JC6 x) (h17 : JC8 x) : False := by unfold JCC2 at h0; unfold JCF2 at h1; unfold JCP1 at h2; unfold PTFS_Q2C0 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JC2 at h13; unfold JC21 at h14; unfold JC4 at h15; unfold JC6 at h16; unfold JC8 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut27 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCF2 x) (h2 : JCP1 x) (h3 : PTFS_Q2C1 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JC2 x) (h14 : JC21 x) (h15 : JC4 x) (h16 : JC6 x) (h17 : JC8 x) : False := by unfold JCC2 at h0; unfold JCF2 at h1; unfold JCP1 at h2; unfold PTFS_Q2C1 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JC2 at h13; unfold JC21 at h14; unfold JC4 at h15; unfold JC6 at h16; unfold JC8 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut28 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCF2 x) (h2 : JCP1 x) (h3 : PTFS_Q2C2 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JC2 x) (h14 : JC21 x) (h15 : JC4 x) (h16 : JC6 x) (h17 : JC8 x) : False := by unfold JCC2 at h0; unfold JCF2 at h1; unfold JCP1 at h2; unfold PTFS_Q2C2 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JC2 at h13; unfold JC21 at h14; unfold JC4 at h15; unfold JC6 at h16; unfold JC8 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut29 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCF3 x) (h2 : JCP1 x) (h3 : PTFS_Q2C0 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JC2 x) (h14 : JC21 x) (h15 : JC4 x) (h16 : JC6 x) (h17 : JC8 x) (h18 : JC9 x) : False := by unfold JCC2 at h0; unfold JCF3 at h1; unfold JCP1 at h2; unfold PTFS_Q2C0 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JC2 at h13; unfold JC21 at h14; unfold JC4 at h15; unfold JC6 at h16; unfold JC8 at h17; unfold JC9 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem jcQ2_cut30 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCF3 x) (h2 : JCP1 x) (h3 : PTFS_Q2C1 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JC2 x) (h14 : JC21 x) (h15 : JC4 x) (h16 : JC6 x) (h17 : JC8 x) (h18 : JC9 x) : False := by unfold JCC2 at h0; unfold JCF3 at h1; unfold JCP1 at h2; unfold PTFS_Q2C1 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JC2 at h13; unfold JC21 at h14; unfold JC4 at h15; unfold JC6 at h16; unfold JC8 at h17; unfold JC9 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem jcQ2_cut31 (x : ℕ→ℚ) (h0 : JCC2 x) (h1 : JCF3 x) (h2 : JCP1 x) (h3 : PTFS_Q2C2 x) (h4 : JC0 x) (h5 : JC1 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JC2 x) (h14 : JC21 x) (h15 : JC4 x) (h16 : JC6 x) (h17 : JC8 x) (h18 : JC9 x) : False := by unfold JCC2 at h0; unfold JCF3 at h1; unfold JCP1 at h2; unfold PTFS_Q2C2 at h3; unfold JC0 at h4; unfold JC1 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JC2 at h13; unfold JC21 at h14; unfold JC4 at h15; unfold JC6 at h16; unfold JC8 at h17; unfold JC9 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]

theorem exclude_joint_cross_q2_6419 (x : ℕ→ℚ) (z : JointCrossRows6419 x)
    (hj : H16JntPF x) (hpt : PTFS_FailQ2 x)
    (hc : CompanionUpper x) (hf : FourthUpper x) (hp : PolarUpper x) (hs : SecondPlaneUpper x) : False := by
  rcases hc with hc | hc <;> rcases hf with hf | hf | hf <;> rcases hp with hp | hp <;> rcases hs with hs | hs <;>
    rcases hj with hj | hj | hj | hj | hj | hj <;> rcases hpt with hpt | hpt | hpt | hpt | hpt
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut8 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut9 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut10 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut11 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut12 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut13 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut14 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut15 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut16 x hc hf hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut17 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut18 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut19 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut17 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut18 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut19 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut17 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut18 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut19 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut17 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut18 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut19 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut17 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut18 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut19 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut17 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut18 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut19 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut17 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut18 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut19 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut17 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut18 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut19 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut20 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut21 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut22 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut20 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut21 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut22 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut20 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut21 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut22 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut20 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut21 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut22 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut23 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut24 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut25 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut23 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut24 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut25 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut23 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut24 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut25 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut23 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut24 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut25 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut26 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut27 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut28 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut26 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut27 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut28 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut26 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut27 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut28 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut26 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut27 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut28 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut26 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut27 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut28 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut26 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut27 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut28 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut26 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut27 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut28 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut26 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut27 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut28 x hc hf hp hpt z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut20 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut21 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut22 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut20 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut21 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut22 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut20 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut21 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut22 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut20 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut21 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut22 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut23 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut24 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut25 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut23 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut24 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut25 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut23 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut24 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut25 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut23 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut24 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut25 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut29 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut30 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut31 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut29 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut30 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut31 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut29 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut30 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut31 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut29 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut30 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut31 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut29 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut30 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut31 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut29 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut30 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut31 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut29 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut30 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut31 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut29 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut30 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut31 x hc hf hp hpt z.jc0 z.jc1 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8 z.jc9
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut20 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut21 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut22 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut20 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut21 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut22 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut20 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut21 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut22 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut20 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut21 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut22 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut2 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut3 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut4 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut5 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut6 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut7 x hj hpt z.jc0 z.jc2 z.jc20 z.jc21 z.jc4 z.jc5
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut23 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut24 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut25 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut23 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut24 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut25 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut23 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut24 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut25 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut0 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut1 x hpt z.jc2 z.jc20 z.jc21 z.jc4 z.jc5 z.jc6 z.jc7
  · exact jcQ2_cut23 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut24 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8
  · exact jcQ2_cut25 x hc hp hpt hs z.jc0 z.jc1 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jc2 z.jc21 z.jc4 z.jc6 z.jc8

/-- Direct bridge: `JointCrossRows6419` + `H16Joint` failure implies `B6412TiltCapture.AffinePass`! -/
theorem affine_pass_H40_of_joint_cross_6419 (q : ℕ) (hq : q = 1 ∨ q = 2)
    (x : ℕ→ℚ) (z : JointCrossRows6419 x) (t n₀ n₁ n₃ E tau : ℤ)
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
  push Not at hno
  rcases hq with rfl | rfl
  · apply exclude_joint_cross_q1_6419 x z fp ?_ hc hf hp hs
    by_contra hok; unfold PTFS_FailQ1 at hok; push Not at hok
    obtain ⟨r0, r1, c0, c1, c2⟩ := hok
    unfold PTFS_R0 at r0; unfold PTFS_R1 at r1; unfold PTFS_Q1C0 at c0; unfold PTFS_Q1C1 at c1; unfold PTFS_Q1C2 at c2
    rw [e1, e4, e5, e7, e23] at r0 r1
    rw [e1, e4, e5, e6, e7, e23] at c0 c1 c2
    have hr0 : 1048575 * (5950 + 720) + 720 * tau ≤ B6412TiltCapture.affineWeight t n₀ n₁ E 0 := by
      unfold B6412TiltCapture.affineWeight
      exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r0])
    have hr1 : 1048575 * (5950 + 720 - 5) + 719 * tau ≤ B6412TiltCapture.affineWeight t n₀ n₁ E 0 - (t + 5242874) := by
      unfold B6412TiltCapture.affineWeight
      exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r1])
    have hc0 : 0 < B6412TiltCapture.cornerScale 1 0 * B6412TiltCapture.encodedCorner 1 0 t n₀ n₁ n₃ E 0 tau := by
      apply (Int.cast_pos (R := ℚ)).mp; norm_num [B6412TiltCapture.cornerScale, B6412TiltCapture.encodedCorner]; push_cast; linarith only [c0]
    have hc1 : 0 < B6412TiltCapture.cornerScale 1 1 * B6412TiltCapture.encodedCorner 1 1 t n₀ n₁ n₃ E 0 tau := by
      apply (Int.cast_pos (R := ℚ)).mp; norm_num [B6412TiltCapture.cornerScale, B6412TiltCapture.encodedCorner]; push_cast; linarith only [c1]
    have hc2 : 0 < B6412TiltCapture.cornerScale 1 2 * B6412TiltCapture.encodedCorner 1 2 t n₀ n₁ n₃ E 0 tau := by
      apply (Int.cast_pos (R := ℚ)).mp; norm_num [B6412TiltCapture.cornerScale, B6412TiltCapture.encodedCorner]; push_cast; linarith only [c2]
    have hle := hno hr0 hr1 hc0 hc1; omega
  · apply exclude_joint_cross_q2_6419 x z fp ?_ hc hf hp hs
    by_contra hok; unfold PTFS_FailQ2 at hok; push Not at hok
    obtain ⟨r0, r1, c0, c1, c2⟩ := hok
    unfold PTFS_R0 at r0; unfold PTFS_R1 at r1; unfold PTFS_Q2C0 at c0; unfold PTFS_Q2C1 at c1; unfold PTFS_Q2C2 at c2
    rw [e1, e4, e5, e7, e23] at r0 r1
    rw [e1, e4, e5, e6, e7, e23] at c0 c1 c2
    have hr0 : 1048575 * (5950 + 720) + 720 * tau ≤ B6412TiltCapture.affineWeight t n₀ n₁ E 0 := by
      unfold B6412TiltCapture.affineWeight
      exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r0])
    have hr1 : 1048575 * (5950 + 720 - 5) + 719 * tau ≤ B6412TiltCapture.affineWeight t n₀ n₁ E 0 - (t + 5242874) := by
      unfold B6412TiltCapture.affineWeight
      exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r1])
    have hc0 : 0 < B6412TiltCapture.cornerScale 2 0 * B6412TiltCapture.encodedCorner 2 0 t n₀ n₁ n₃ E 0 tau := by
      apply (Int.cast_pos (R := ℚ)).mp; norm_num [B6412TiltCapture.cornerScale, B6412TiltCapture.encodedCorner]; push_cast; linarith only [c0]
    have hc1 : 0 < B6412TiltCapture.cornerScale 2 1 * B6412TiltCapture.encodedCorner 2 1 t n₀ n₁ n₃ E 0 tau := by
      apply (Int.cast_pos (R := ℚ)).mp; norm_num [B6412TiltCapture.cornerScale, B6412TiltCapture.encodedCorner]; push_cast; linarith only [c1]
    have hc2 : 0 < B6412TiltCapture.cornerScale 2 2 * B6412TiltCapture.encodedCorner 2 2 t n₀ n₁ n₃ E 0 tau := by
      apply (Int.cast_pos (R := ℚ)).mp; norm_num [B6412TiltCapture.cornerScale, B6412TiltCapture.encodedCorner]; push_cast; linarith only [c2]
    have hle := hno hr0 hr1 hc0 hc1; omega

end ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6419Wall2Cuts

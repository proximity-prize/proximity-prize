import ProximityPrize.SubmissionLower.Band2295_HelperForbid
import ProximityPrize.SubmissionLower.Band2295_PairBanks

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Koala6971.Band2295.RescueSrc
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_mul seedDegree_mul)
open _root_.Lower6960 _root_.Research6969 Research6966
open PhysicalWindow
open Koala6971.Band2295.Helper5 (helperBank helperCutoff helperReserve helperU bankAt)
open Koala6971.Band2295.HelperForbid (avoiding_of_tri_cover shrink_core)
open Koala6971.Band2295.PairBanks (bankP5 bankP5_ok)
open scoped Classical

private theorem bank_ok (m b j u N P : ℕ)
    (jm : 2 * j ≤ m) (mb : m + j ≤ b + 1) (jb : 2 * j ≤ b) (small : b < K1.p)
    (rows : 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j = 6 * N)
    (pole : Nat.ble (Nat.add (PoleAffine6970.chargePrefix (b + 1) (j + 1) (b - j + 1))
      (ZPoleFast.tailSumF b j (Nat.mul 2 j))) P = true) :
    P3_7_1.BankOK ⟨⟨m, b, j, u⟩, N, P⟩ := by
  have actual := P1_7_1_2.six_nodeRows ⟨m, b, j, u⟩ jm mb
  change 6 * P1_7_1.nodeRows ⟨m, b, j, u⟩ = 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows ⟨m, b, j, u⟩ = N; omega,
    ZPoleFast.certified_of_fast b j P jb pole, small⟩

/-! ### 1. Heavy-Pair Avoidance Banks (`PW5H = bankP5 150000 @ 450`, `PD5H = bankP5 508000 @ 600`) -/

/-- Heavy non-affine prime predicate (`a = 2 s ≥ 19 | a = 3 s ≥ 11 | a = 4 s ≥ 10 | a = 5 s ≥ 8 | a = 6 s ≥ 7 | a ≥ 7 s ≥ 1`). -/
def IsHeavy (G : Jet) : Prop :=
  (2 ≤ jetDegree G ∧ 19 ≤ seedDegree G) ∨
  (3 ≤ jetDegree G ∧ 11 ≤ seedDegree G) ∨
  (4 ≤ jetDegree G ∧ 10 ≤ seedDegree G) ∨
  (5 ≤ jetDegree G ∧ 8 ≤ seedDegree G) ∨
  (6 ≤ jetDegree G ∧ 7 ≤ seedDegree G) ∨
  (7 ≤ jetDegree G ∧ 1 ≤ seedDegree G)

theorem avoiding_either_of_cover (req : Request) (ends : List ℕ)
    (hr : P3_7_1.BankOK req.bank) (hsl : req.slope = 2)
    (hJ : req.shape.J < 131071 - 2325) (hres : 2 * req.reserve ≤ req.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179720 2295 req.reserve)
    (hU : req.shape.U < K1.p)
    (hcov : Cover (Triangular req) 2325 2295 ends)
    {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hdeg : req.jet ≤ jetDegree G₁ + jetDegree G₂)
    (hwt : req.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw +
      RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hseed : req.seed ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word req.shape (req.top h - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word req.shape (req.top h - 1), ¬ G₂ ∣ Q) := by
  obtain ⟨a, b, ha, hb, hble, htri⟩ := covered hcov lo hi
  by_contra hboth
  push Not at hboth
  obtain ⟨all₁, all₂⟩ := hboth
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hwide : req.shape.B * (131071 - h) < req.top h :=
    Lower6960.HelperSource.width_at_height req.bank 179720 2295 h req.reserve
      lo (hi.trans (by decide)) hres hw
  have hnz : 0 < req.top h := (Nat.zero_le _).trans_lt hwide
  have hpos := PhysicalWindow.triangle_positive req hp ha hb (hJ.trans_le (by omega)) (by omega) htri
  have dg : req.jet ≤ jetDegree (G₁ * G₂) := by
    rw [jetDegree_mul irr₁.ne_zero irr₂.ne_zero]; exact hdeg
  have ds : req.slope ≤ (G₁ * G₂).natDegree := by
    rw [hsl, natDegree_mul irr₁.ne_zero irr₂.ne_zero]; omega
  have du : req.seed ≤ seedDegree (G₁ * G₂) := by
    rw [seedDegree_mul irr₁.ne_zero irr₂.ne_zero]; exact hseed
  have dw : req.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) (M₁.mul M₂).raw := by
    change _ ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) (M₁.raw * M₂.raw)
    rw [RawPhysicalDegree.weight_product _ _ M₁.primitive.ne_zero M₂.primitive.ne_zero]
    exact hwt
  exact HelperAvoidance.triangle_contradiction hp hl Crt word req.bank (M₁.mul M₂)
    (mul_ne_zero irr₁.ne_zero irr₂.ne_zero) dg ds dw du
    hr.moment.2 hnz hwide.le hr.nodes hr.moment.1 hpos fun W hW P hP => by
      apply Lower6960.HelperPrefix.product_power cop
      · apply RectangularHelperShift.common_power hp hW Crt word req.shape _ irr₁ s₁ u₁ hU _ P hP
        rw [RectangularHelperShift.all_axes]; exact all₁
      · apply RectangularHelperShift.common_power hp hW Crt word req.shape _ irr₂ s₂ u₂ hU _ P hP
        rw [RectangularHelperShift.all_axes]; exact all₂

abbrev bankPW5H : P1_7.Bank := bankP5 150000
abbrev bankPD5H : P1_7.Bank := bankP5 508000

private def req_PW5H_p4 : Request := ⟨bankPW5H, 450, 4, 2, 514980, 38⟩
private theorem av_PW5H_p4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hd : 4 ≤ jetDegree G₁ + jetDegree G₂)
    (hw : 514980 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw + RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hs : 38 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word bankPW5H.shape (Lower6960.HelperSource.cutoffCount bankPW5H.shape 179720 h 450 - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankPW5H.shape (Lower6960.HelperSource.cutoffCount bankPW5H.shape 179720 h 450 - 1), ¬ G₂ ∣ Q) :=
  avoiding_either_of_cover req_PW5H_p4 [2319, 2325] (bankP5_ok _) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd hw hs

private def req_PW5H_p5 : Request := ⟨bankPW5H, 450, 5, 2, 643725, 30⟩
private theorem av_PW5H_p5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hd : 5 ≤ jetDegree G₁ + jetDegree G₂)
    (hw : 643725 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw + RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hs : 30 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word bankPW5H.shape (Lower6960.HelperSource.cutoffCount bankPW5H.shape 179720 h 450 - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankPW5H.shape (Lower6960.HelperSource.cutoffCount bankPW5H.shape 179720 h 450 - 1), ¬ G₂ ∣ Q) :=
  avoiding_either_of_cover req_PW5H_p5 [2310, 2325] (bankP5_ok _) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd hw hs

private def req_PW5H_p6 : Request := ⟨bankPW5H, 450, 6, 2, 772470, 22⟩
private theorem av_PW5H_p6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hd : 6 ≤ jetDegree G₁ + jetDegree G₂)
    (hw : 772470 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw + RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hs : 22 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word bankPW5H.shape (Lower6960.HelperSource.cutoffCount bankPW5H.shape 179720 h 450 - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankPW5H.shape (Lower6960.HelperSource.cutoffCount bankPW5H.shape 179720 h 450 - 1), ¬ G₂ ∣ Q) :=
  avoiding_either_of_cover req_PW5H_p6 [2306, 2325] (bankP5_ok _) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd hw hs

private def req_PW5H_p7 : Request := ⟨bankPW5H, 450, 7, 2, 901215, 21⟩
private theorem av_PW5H_p7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hd : 7 ≤ jetDegree G₁ + jetDegree G₂)
    (hw : 901215 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw + RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hs : 21 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word bankPW5H.shape (Lower6960.HelperSource.cutoffCount bankPW5H.shape 179720 h 450 - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankPW5H.shape (Lower6960.HelperSource.cutoffCount bankPW5H.shape 179720 h 450 - 1), ¬ G₂ ∣ Q) :=
  avoiding_either_of_cover req_PW5H_p7 [2325] (bankP5_ok _) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd hw hs

private def req_PW5H_p8 : Request := ⟨bankPW5H, 450, 8, 2, 1029960, 19⟩
private theorem av_PW5H_p8 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hd : 8 ≤ jetDegree G₁ + jetDegree G₂)
    (hw : 1029960 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw + RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hs : 19 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word bankPW5H.shape (Lower6960.HelperSource.cutoffCount bankPW5H.shape 179720 h 450 - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankPW5H.shape (Lower6960.HelperSource.cutoffCount bankPW5H.shape 179720 h 450 - 1), ¬ G₂ ∣ Q) :=
  avoiding_either_of_cover req_PW5H_p8 [2325] (bankP5_ok _) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd hw hs

private def req_PW5H_p9 : Request := ⟨bankPW5H, 450, 9, 2, 1158705, 18⟩
private theorem av_PW5H_p9 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hd : 9 ≤ jetDegree G₁ + jetDegree G₂)
    (hw : 1158705 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw + RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hs : 18 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word bankPW5H.shape (Lower6960.HelperSource.cutoffCount bankPW5H.shape 179720 h 450 - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankPW5H.shape (Lower6960.HelperSource.cutoffCount bankPW5H.shape 179720 h 450 - 1), ¬ G₂ ∣ Q) :=
  avoiding_either_of_cover req_PW5H_p9 [2325] (bankP5_ok _) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd hw hs

private def req_PW5H_p10 : Request := ⟨bankPW5H, 450, 10, 2, 1287450, 12⟩
private theorem av_PW5H_p10 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hd : 10 ≤ jetDegree G₁ + jetDegree G₂)
    (hw : 1287450 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw + RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hs : 12 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word bankPW5H.shape (Lower6960.HelperSource.cutoffCount bankPW5H.shape 179720 h 450 - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankPW5H.shape (Lower6960.HelperSource.cutoffCount bankPW5H.shape 179720 h 450 - 1), ¬ G₂ ∣ Q) :=
  avoiding_either_of_cover req_PW5H_p10 [2325] (bankP5_ok _) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd hw hs

private def req_PW5H_p11 : Request := ⟨bankPW5H, 450, 11, 2, 1416195, 11⟩
private theorem av_PW5H_p11 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hd : 11 ≤ jetDegree G₁ + jetDegree G₂)
    (hw : 1416195 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw + RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hs : 11 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word bankPW5H.shape (Lower6960.HelperSource.cutoffCount bankPW5H.shape 179720 h 450 - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankPW5H.shape (Lower6960.HelperSource.cutoffCount bankPW5H.shape 179720 h 450 - 1), ¬ G₂ ∣ Q) :=
  avoiding_either_of_cover req_PW5H_p11 [2325] (bankP5_ok _) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd hw hs

private def req_PW5H_p12 : Request := ⟨bankPW5H, 450, 12, 2, 1544940, 9⟩
private theorem av_PW5H_p12 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hd : 12 ≤ jetDegree G₁ + jetDegree G₂)
    (hw : 1544940 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw + RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hs : 9 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word bankPW5H.shape (Lower6960.HelperSource.cutoffCount bankPW5H.shape 179720 h 450 - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankPW5H.shape (Lower6960.HelperSource.cutoffCount bankPW5H.shape 179720 h 450 - 1), ¬ G₂ ∣ Q) :=
  avoiding_either_of_cover req_PW5H_p12 [2325] (bankP5_ok _) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd hw hs

private def req_PW5H_p13 : Request := ⟨bankPW5H, 450, 13, 2, 1673685, 8⟩
private theorem av_PW5H_p13 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hd : 13 ≤ jetDegree G₁ + jetDegree G₂)
    (hw : 1673685 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw + RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hs : 8 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word bankPW5H.shape (Lower6960.HelperSource.cutoffCount bankPW5H.shape 179720 h 450 - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankPW5H.shape (Lower6960.HelperSource.cutoffCount bankPW5H.shape 179720 h 450 - 1), ¬ G₂ ∣ Q) :=
  avoiding_either_of_cover req_PW5H_p13 [2325] (bankP5_ok _) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd hw hs

private def req_PW5H_p14 : Request := ⟨bankPW5H, 450, 14, 2, 1802430, 2⟩
private theorem av_PW5H_p14 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hd : 14 ≤ jetDegree G₁ + jetDegree G₂)
    (hw : 1802430 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw + RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hs : 2 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word bankPW5H.shape (Lower6960.HelperSource.cutoffCount bankPW5H.shape 179720 h 450 - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankPW5H.shape (Lower6960.HelperSource.cutoffCount bankPW5H.shape 179720 h 450 - 1), ¬ G₂ ∣ Q) :=
  avoiding_either_of_cover req_PW5H_p14 [2325] (bankP5_ok _) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd hw hs

theorem avoiding_PW5H_heavy {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (h1 : IsHeavy G₁) (h2 : IsHeavy G₂)
    (hw1 : jetDegree G₁ * (131071 - h - 1) ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw)
    (hw2 : jetDegree G₂ * (131071 - h - 1) ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw) :
    (∃ Q ∈ evaluated Crt word bankPW5H.shape (Lower6960.HelperSource.cutoffCount bankPW5H.shape 179720 h 450 - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankPW5H.shape (Lower6960.HelperSource.cutoffCount bankPW5H.shape 179720 h 450 - 1), ¬ G₂ ∣ Q) := by
  have hbase : 128745 ≤ 131071 - h - 1 := by omega
  have hwt_of : ∀ k, k ≤ jetDegree G₁ + jetDegree G₂ → k * 128745 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw + RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw := by
    intro k hk
    calc k * 128745 ≤ (jetDegree G₁ + jetDegree G₂) * 128745 := Nat.mul_le_mul_right _ hk
      _ = jetDegree G₁ * 128745 + jetDegree G₂ * 128745 := Nat.add_mul ..
      _ ≤ jetDegree G₁ * (131071 - h - 1) + jetDegree G₂ * (131071 - h - 1) := Nat.add_le_add (Nat.mul_le_mul_left _ hbase) (Nat.mul_le_mul_left _ hbase)
      _ ≤ _ := Nat.add_le_add hw1 hw2
  rcases h1 with ⟨d1, t1⟩ | ⟨d1, t1⟩ | ⟨d1, t1⟩ | ⟨d1, t1⟩ | ⟨d1, t1⟩ | ⟨d1, t1⟩ <;>
  rcases h2 with ⟨d2, t2⟩ | ⟨d2, t2⟩ | ⟨d2, t2⟩ | ⟨d2, t2⟩ | ⟨d2, t2⟩ | ⟨d2, t2⟩
  · exact av_PW5H_p4 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 4 (by omega)) (by omega)
  · exact av_PW5H_p5 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 5 (by omega)) (by omega)
  · exact av_PW5H_p6 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 6 (by omega)) (by omega)
  · exact av_PW5H_p7 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 7 (by omega)) (by omega)
  · exact av_PW5H_p8 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 8 (by omega)) (by omega)
  · exact av_PW5H_p9 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 9 (by omega)) (by omega)
  · exact av_PW5H_p5 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 5 (by omega)) (by omega)
  · exact av_PW5H_p6 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 6 (by omega)) (by omega)
  · exact av_PW5H_p7 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 7 (by omega)) (by omega)
  · exact av_PW5H_p8 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 8 (by omega)) (by omega)
  · exact av_PW5H_p9 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 9 (by omega)) (by omega)
  · exact av_PW5H_p10 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 10 (by omega)) (by omega)
  · exact av_PW5H_p6 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 6 (by omega)) (by omega)
  · exact av_PW5H_p7 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 7 (by omega)) (by omega)
  · exact av_PW5H_p8 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 8 (by omega)) (by omega)
  · exact av_PW5H_p9 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 9 (by omega)) (by omega)
  · exact av_PW5H_p10 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 10 (by omega)) (by omega)
  · exact av_PW5H_p11 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 11 (by omega)) (by omega)
  · exact av_PW5H_p7 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 7 (by omega)) (by omega)
  · exact av_PW5H_p8 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 8 (by omega)) (by omega)
  · exact av_PW5H_p9 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 9 (by omega)) (by omega)
  · exact av_PW5H_p10 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 10 (by omega)) (by omega)
  · exact av_PW5H_p11 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 11 (by omega)) (by omega)
  · exact av_PW5H_p12 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 12 (by omega)) (by omega)
  · exact av_PW5H_p8 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 8 (by omega)) (by omega)
  · exact av_PW5H_p9 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 9 (by omega)) (by omega)
  · exact av_PW5H_p10 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 10 (by omega)) (by omega)
  · exact av_PW5H_p11 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 11 (by omega)) (by omega)
  · exact av_PW5H_p12 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 12 (by omega)) (by omega)
  · exact av_PW5H_p13 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 13 (by omega)) (by omega)
  · exact av_PW5H_p9 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 9 (by omega)) (by omega)
  · exact av_PW5H_p10 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 10 (by omega)) (by omega)
  · exact av_PW5H_p11 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 11 (by omega)) (by omega)
  · exact av_PW5H_p12 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 12 (by omega)) (by omega)
  · exact av_PW5H_p13 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 13 (by omega)) (by omega)
  · exact av_PW5H_p14 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 14 (by omega)) (by omega)

private def req_PD5H_p4 : Request := ⟨bankPD5H, 600, 4, 2, 514980, 38⟩
private theorem av_PD5H_p4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hd : 4 ≤ jetDegree G₁ + jetDegree G₂)
    (hw : 514980 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw + RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hs : 38 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word bankPD5H.shape (Lower6960.HelperSource.cutoffCount bankPD5H.shape 179720 h 600 - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankPD5H.shape (Lower6960.HelperSource.cutoffCount bankPD5H.shape 179720 h 600 - 1), ¬ G₂ ∣ Q) :=
  avoiding_either_of_cover req_PD5H_p4 [2325] (bankP5_ok _) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd hw hs

private def req_PD5H_p5 : Request := ⟨bankPD5H, 600, 5, 2, 643725, 30⟩
private theorem av_PD5H_p5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hd : 5 ≤ jetDegree G₁ + jetDegree G₂)
    (hw : 643725 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw + RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hs : 30 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word bankPD5H.shape (Lower6960.HelperSource.cutoffCount bankPD5H.shape 179720 h 600 - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankPD5H.shape (Lower6960.HelperSource.cutoffCount bankPD5H.shape 179720 h 600 - 1), ¬ G₂ ∣ Q) :=
  avoiding_either_of_cover req_PD5H_p5 [2325] (bankP5_ok _) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd hw hs

private def req_PD5H_p6 : Request := ⟨bankPD5H, 600, 6, 2, 772470, 22⟩
private theorem av_PD5H_p6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hd : 6 ≤ jetDegree G₁ + jetDegree G₂)
    (hw : 772470 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw + RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hs : 22 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word bankPD5H.shape (Lower6960.HelperSource.cutoffCount bankPD5H.shape 179720 h 600 - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankPD5H.shape (Lower6960.HelperSource.cutoffCount bankPD5H.shape 179720 h 600 - 1), ¬ G₂ ∣ Q) :=
  avoiding_either_of_cover req_PD5H_p6 [2325] (bankP5_ok _) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd hw hs

private def req_PD5H_p7 : Request := ⟨bankPD5H, 600, 7, 2, 901215, 21⟩
private theorem av_PD5H_p7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hd : 7 ≤ jetDegree G₁ + jetDegree G₂)
    (hw : 901215 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw + RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hs : 21 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word bankPD5H.shape (Lower6960.HelperSource.cutoffCount bankPD5H.shape 179720 h 600 - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankPD5H.shape (Lower6960.HelperSource.cutoffCount bankPD5H.shape 179720 h 600 - 1), ¬ G₂ ∣ Q) :=
  avoiding_either_of_cover req_PD5H_p7 [2325] (bankP5_ok _) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd hw hs

private def req_PD5H_p8 : Request := ⟨bankPD5H, 600, 8, 2, 1029960, 19⟩
private theorem av_PD5H_p8 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hd : 8 ≤ jetDegree G₁ + jetDegree G₂)
    (hw : 1029960 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw + RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hs : 19 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word bankPD5H.shape (Lower6960.HelperSource.cutoffCount bankPD5H.shape 179720 h 600 - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankPD5H.shape (Lower6960.HelperSource.cutoffCount bankPD5H.shape 179720 h 600 - 1), ¬ G₂ ∣ Q) :=
  avoiding_either_of_cover req_PD5H_p8 [2325] (bankP5_ok _) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd hw hs

private def req_PD5H_p9 : Request := ⟨bankPD5H, 600, 9, 2, 1158705, 18⟩
private theorem av_PD5H_p9 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hd : 9 ≤ jetDegree G₁ + jetDegree G₂)
    (hw : 1158705 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw + RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hs : 18 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word bankPD5H.shape (Lower6960.HelperSource.cutoffCount bankPD5H.shape 179720 h 600 - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankPD5H.shape (Lower6960.HelperSource.cutoffCount bankPD5H.shape 179720 h 600 - 1), ¬ G₂ ∣ Q) :=
  avoiding_either_of_cover req_PD5H_p9 [2325] (bankP5_ok _) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd hw hs

private def req_PD5H_p10 : Request := ⟨bankPD5H, 600, 10, 2, 1287450, 12⟩
private theorem av_PD5H_p10 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hd : 10 ≤ jetDegree G₁ + jetDegree G₂)
    (hw : 1287450 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw + RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hs : 12 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word bankPD5H.shape (Lower6960.HelperSource.cutoffCount bankPD5H.shape 179720 h 600 - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankPD5H.shape (Lower6960.HelperSource.cutoffCount bankPD5H.shape 179720 h 600 - 1), ¬ G₂ ∣ Q) :=
  avoiding_either_of_cover req_PD5H_p10 [2325] (bankP5_ok _) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd hw hs

private def req_PD5H_p11 : Request := ⟨bankPD5H, 600, 11, 2, 1416195, 11⟩
private theorem av_PD5H_p11 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hd : 11 ≤ jetDegree G₁ + jetDegree G₂)
    (hw : 1416195 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw + RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hs : 11 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word bankPD5H.shape (Lower6960.HelperSource.cutoffCount bankPD5H.shape 179720 h 600 - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankPD5H.shape (Lower6960.HelperSource.cutoffCount bankPD5H.shape 179720 h 600 - 1), ¬ G₂ ∣ Q) :=
  avoiding_either_of_cover req_PD5H_p11 [2325] (bankP5_ok _) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd hw hs

private def req_PD5H_p12 : Request := ⟨bankPD5H, 600, 12, 2, 1544940, 9⟩
private theorem av_PD5H_p12 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hd : 12 ≤ jetDegree G₁ + jetDegree G₂)
    (hw : 1544940 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw + RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hs : 9 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word bankPD5H.shape (Lower6960.HelperSource.cutoffCount bankPD5H.shape 179720 h 600 - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankPD5H.shape (Lower6960.HelperSource.cutoffCount bankPD5H.shape 179720 h 600 - 1), ¬ G₂ ∣ Q) :=
  avoiding_either_of_cover req_PD5H_p12 [2325] (bankP5_ok _) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd hw hs

private def req_PD5H_p13 : Request := ⟨bankPD5H, 600, 13, 2, 1673685, 8⟩
private theorem av_PD5H_p13 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hd : 13 ≤ jetDegree G₁ + jetDegree G₂)
    (hw : 1673685 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw + RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hs : 8 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word bankPD5H.shape (Lower6960.HelperSource.cutoffCount bankPD5H.shape 179720 h 600 - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankPD5H.shape (Lower6960.HelperSource.cutoffCount bankPD5H.shape 179720 h 600 - 1), ¬ G₂ ∣ Q) :=
  avoiding_either_of_cover req_PD5H_p13 [2325] (bankP5_ok _) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd hw hs

private def req_PD5H_p14 : Request := ⟨bankPD5H, 600, 14, 2, 1802430, 2⟩
private theorem av_PD5H_p14 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hd : 14 ≤ jetDegree G₁ + jetDegree G₂)
    (hw : 1802430 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw + RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hs : 2 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word bankPD5H.shape (Lower6960.HelperSource.cutoffCount bankPD5H.shape 179720 h 600 - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankPD5H.shape (Lower6960.HelperSource.cutoffCount bankPD5H.shape 179720 h 600 - 1), ¬ G₂ ∣ Q) :=
  avoiding_either_of_cover req_PD5H_p14 [2325] (bankP5_ok _) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd hw hs

theorem avoiding_PD5H_heavy {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (h1 : IsHeavy G₁) (h2 : IsHeavy G₂)
    (hw1 : jetDegree G₁ * (131071 - h - 1) ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw)
    (hw2 : jetDegree G₂ * (131071 - h - 1) ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw) :
    (∃ Q ∈ evaluated Crt word bankPD5H.shape (Lower6960.HelperSource.cutoffCount bankPD5H.shape 179720 h 600 - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankPD5H.shape (Lower6960.HelperSource.cutoffCount bankPD5H.shape 179720 h 600 - 1), ¬ G₂ ∣ Q) := by
  have hbase : 128745 ≤ 131071 - h - 1 := by omega
  have hwt_of : ∀ k, k ≤ jetDegree G₁ + jetDegree G₂ → k * 128745 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw + RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw := by
    intro k hk
    calc k * 128745 ≤ (jetDegree G₁ + jetDegree G₂) * 128745 := Nat.mul_le_mul_right _ hk
      _ = jetDegree G₁ * 128745 + jetDegree G₂ * 128745 := Nat.add_mul ..
      _ ≤ jetDegree G₁ * (131071 - h - 1) + jetDegree G₂ * (131071 - h - 1) := Nat.add_le_add (Nat.mul_le_mul_left _ hbase) (Nat.mul_le_mul_left _ hbase)
      _ ≤ _ := Nat.add_le_add hw1 hw2
  rcases h1 with ⟨d1, t1⟩ | ⟨d1, t1⟩ | ⟨d1, t1⟩ | ⟨d1, t1⟩ | ⟨d1, t1⟩ | ⟨d1, t1⟩ <;>
  rcases h2 with ⟨d2, t2⟩ | ⟨d2, t2⟩ | ⟨d2, t2⟩ | ⟨d2, t2⟩ | ⟨d2, t2⟩ | ⟨d2, t2⟩
  · exact av_PD5H_p4 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 4 (by omega)) (by omega)
  · exact av_PD5H_p5 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 5 (by omega)) (by omega)
  · exact av_PD5H_p6 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 6 (by omega)) (by omega)
  · exact av_PD5H_p7 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 7 (by omega)) (by omega)
  · exact av_PD5H_p8 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 8 (by omega)) (by omega)
  · exact av_PD5H_p9 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 9 (by omega)) (by omega)
  · exact av_PD5H_p5 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 5 (by omega)) (by omega)
  · exact av_PD5H_p6 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 6 (by omega)) (by omega)
  · exact av_PD5H_p7 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 7 (by omega)) (by omega)
  · exact av_PD5H_p8 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 8 (by omega)) (by omega)
  · exact av_PD5H_p9 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 9 (by omega)) (by omega)
  · exact av_PD5H_p10 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 10 (by omega)) (by omega)
  · exact av_PD5H_p6 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 6 (by omega)) (by omega)
  · exact av_PD5H_p7 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 7 (by omega)) (by omega)
  · exact av_PD5H_p8 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 8 (by omega)) (by omega)
  · exact av_PD5H_p9 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 9 (by omega)) (by omega)
  · exact av_PD5H_p10 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 10 (by omega)) (by omega)
  · exact av_PD5H_p11 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 11 (by omega)) (by omega)
  · exact av_PD5H_p7 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 7 (by omega)) (by omega)
  · exact av_PD5H_p8 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 8 (by omega)) (by omega)
  · exact av_PD5H_p9 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 9 (by omega)) (by omega)
  · exact av_PD5H_p10 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 10 (by omega)) (by omega)
  · exact av_PD5H_p11 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 11 (by omega)) (by omega)
  · exact av_PD5H_p12 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 12 (by omega)) (by omega)
  · exact av_PD5H_p8 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 8 (by omega)) (by omega)
  · exact av_PD5H_p9 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 9 (by omega)) (by omega)
  · exact av_PD5H_p10 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 10 (by omega)) (by omega)
  · exact av_PD5H_p11 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 11 (by omega)) (by omega)
  · exact av_PD5H_p12 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 12 (by omega)) (by omega)
  · exact av_PD5H_p13 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 13 (by omega)) (by omega)
  · exact av_PD5H_p9 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 9 (by omega)) (by omega)
  · exact av_PD5H_p10 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 10 (by omega)) (by omega)
  · exact av_PD5H_p11 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 11 (by omega)) (by omega)
  · exact av_PD5H_p12 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 12 (by omega)) (by omega)
  · exact av_PD5H_p13 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 13 (by omega)) (by omega)
  · exact av_PD5H_p14 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ (by omega) (hwt_of 14 (by omega)) (by omega)

/-! ### 2. New `MainHead` Shrinking Certs -/

theorem shr_hvy_0_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 19 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 4280).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 4280).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 0 4280).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 4280).shape (helperCutoff 0 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 4280 2 257491 19 [2322, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_0_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 11 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 4280).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 4280).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 0 4280).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 4280).shape (helperCutoff 0 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 4280 3 386237 11 [2298, 2313, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_0_a4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 10 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 4280).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 4280).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 0 4280).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 4280).shape (helperCutoff 0 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 4280 4 514983 10 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_0_a5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 8 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 4280).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 4280).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 0 4280).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 4280).shape (helperCutoff 0 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 4280 5 643729 8 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_0_a6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 6 ≤ jetDegree G) (wd : 772475 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 7 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 4280).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 4280).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 0 4280).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 4280).shape (helperCutoff 0 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 4280 6 772475 7 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_0_a7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 7 ≤ jetDegree G) (wd : 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 4280).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 4280).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 0 4280).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 4280).shape (helperCutoff 0 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 4280 7 901221 1 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_1_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 19 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 5040).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 5040).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 1 5040).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 5040).shape (helperCutoff 1 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 5040 2 257491 19 [2322, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_1_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 11 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 5040).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 5040).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 1 5040).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 5040).shape (helperCutoff 1 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 5040 3 386237 11 [2298, 2313, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_1_a4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 10 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 5040).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 5040).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 1 5040).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 5040).shape (helperCutoff 1 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 5040 4 514983 10 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_1_a5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 8 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 5040).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 5040).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 1 5040).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 5040).shape (helperCutoff 1 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 5040 5 643729 8 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_1_a6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 6 ≤ jetDegree G) (wd : 772475 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 7 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 5040).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 5040).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 1 5040).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 5040).shape (helperCutoff 1 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 5040 6 772475 7 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_1_a7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 7 ≤ jetDegree G) (wd : 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 5040).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 5040).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 1 5040).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 5040).shape (helperCutoff 1 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 5040 7 901221 1 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_2_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 19 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 6600).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 6600).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 6600).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 6600).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 6600 2 257491 19 [2320, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_2_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 11 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 6600).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 6600).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 6600).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 6600).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 6600 3 386237 11 [2298, 2311, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_2_a4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 10 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 6600).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 6600).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 6600).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 6600).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 6600 4 514983 10 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_2_a5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 8 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 6600).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 6600).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 6600).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 6600).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 6600 5 643729 8 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_2_a6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 6 ≤ jetDegree G) (wd : 772475 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 7 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 6600).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 6600).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 6600).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 6600).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 6600 6 772475 7 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_2_a7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 7 ≤ jetDegree G) (wd : 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 6600).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 6600).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 6600).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 6600).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 6600 7 901221 1 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_3_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 19 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 13180).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 13180).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 13180).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 13180).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 13180 2 257491 19 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_3_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 11 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 13180).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 13180).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 13180).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 13180).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 13180 3 386237 11 [2298, 2310, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_3_a4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 10 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 13180).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 13180).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 13180).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 13180).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 13180 4 514983 10 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_3_a5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 8 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 13180).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 13180).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 13180).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 13180).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 13180 5 643729 8 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_3_a6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 6 ≤ jetDegree G) (wd : 772475 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 7 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 13180).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 13180).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 13180).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 13180).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 13180 6 772475 7 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_3_a7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 7 ≤ jetDegree G) (wd : 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 13180).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 13180).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 13180).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 13180).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 13180 7 901221 1 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_4_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 19 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 28840).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 28840).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 28840).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 28840).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 28840 2 257491 19 [2323, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_4_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 11 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 28840).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 28840).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 28840).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 28840).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 28840 3 386237 11 [2298, 2309, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_4_a4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 10 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 28840).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 28840).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 28840).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 28840).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 28840 4 514983 10 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_4_a5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 8 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 28840).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 28840).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 28840).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 28840).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 28840 5 643729 8 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_4_a6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 6 ≤ jetDegree G) (wd : 772475 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 7 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 28840).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 28840).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 28840).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 28840).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 28840 6 772475 7 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_4_a7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 7 ≤ jetDegree G) (wd : 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 28840).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 28840).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 28840).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 28840).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 28840 7 901221 1 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_0_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 24 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 3870).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 3870).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 0 3870).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 3870).shape (helperCutoff 0 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 3870 2 257491 24 [2298, 2313, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_0_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 20 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 3870).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 3870).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 0 3870).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 3870).shape (helperCutoff 0 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 3870 3 386237 20 [2307, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_0_a4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 16 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 3870).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 3870).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 0 3870).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 3870).shape (helperCutoff 0 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 3870 4 514983 16 [2321, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_0_a5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 11 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 3870).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 3870).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 0 3870).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 3870).shape (helperCutoff 0 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 3870 5 643729 11 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_0_a6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 6 ≤ jetDegree G) (wd : 772475 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 6 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 3870).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 3870).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 0 3870).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 3870).shape (helperCutoff 0 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 3870 6 772475 6 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_0_a7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 7 ≤ jetDegree G) (wd : 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 3870).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 3870).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 0 3870).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 3870).shape (helperCutoff 0 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 3870 7 901221 1 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_1_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 24 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 4515).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4515).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 1 4515).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4515).shape (helperCutoff 1 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4515 2 257491 24 [2298, 2313, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_1_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 20 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 4515).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4515).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 1 4515).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4515).shape (helperCutoff 1 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4515 3 386237 20 [2307, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_1_a4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 16 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 4515).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4515).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 1 4515).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4515).shape (helperCutoff 1 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4515 4 514983 16 [2321, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_1_a5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 11 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 4515).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4515).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 1 4515).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4515).shape (helperCutoff 1 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4515 5 643729 11 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_1_a6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 6 ≤ jetDegree G) (wd : 772475 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 6 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 4515).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4515).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 1 4515).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4515).shape (helperCutoff 1 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4515 6 772475 6 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_1_a7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 7 ≤ jetDegree G) (wd : 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 4515).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4515).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 1 4515).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4515).shape (helperCutoff 1 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4515 7 901221 1 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_2_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 24 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 5925).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 5925).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 5925).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 5925).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 5925 2 257491 24 [2298, 2311, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_2_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 20 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 5925).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 5925).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 5925).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 5925).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 5925 3 386237 20 [2306, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_2_a4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 16 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 5925).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 5925).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 5925).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 5925).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 5925 4 514983 16 [2318, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_2_a5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 11 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 5925).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 5925).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 5925).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 5925).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 5925 5 643729 11 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_2_a6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 6 ≤ jetDegree G) (wd : 772475 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 6 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 5925).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 5925).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 5925).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 5925).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 5925 6 772475 6 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_2_a7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 7 ≤ jetDegree G) (wd : 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 5925).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 5925).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 5925).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 5925).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 5925 7 901221 1 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_3_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 24 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11780 2 257491 24 [2298, 2310, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_3_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 20 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11780 3 386237 20 [2297, 2306, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_3_a4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 16 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11780 4 514983 16 [2299, 2314, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_3_a5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 11 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11780 5 643729 11 [2298, 2310, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_3_a6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 6 ≤ jetDegree G) (wd : 772475 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 6 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11780 6 772475 6 [2303, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_3_a7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 7 ≤ jetDegree G) (wd : 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11780 7 901221 1 [2314, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_4_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 24 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 25750).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 25750).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 25750).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 25750).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 25750 2 257491 24 [2298, 2309, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_4_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 20 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 25750).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 25750).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 25750).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 25750).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 25750 3 386237 20 [2301, 2321, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_4_a4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 16 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 25750).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 25750).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 25750).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 25750).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 25750 4 514983 16 [2308, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_4_a5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 11 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 25750).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 25750).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 25750).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 25750).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 25750 5 643729 11 [2312, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_4_a6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 6 ≤ jetDegree G) (wd : 772475 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 6 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 25750).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 25750).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 25750).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 25750).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 25750 6 772475 6 [2322, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_D_4_a7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 7 ≤ jetDegree G) (wd : 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 25750).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 25750).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 25750).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 25750).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 25750 7 901221 1 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_0_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 25 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 3815).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 3815).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 0 3815).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 3815).shape (helperCutoff 0 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 3815 2 257491 25 [2298, 2313, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_0_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 21 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 3815).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 3815).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 0 3815).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 3815).shape (helperCutoff 0 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 3815 3 386237 21 [2305, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_0_a4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 17 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 3815).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 3815).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 0 3815).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 3815).shape (helperCutoff 0 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 3815 4 514983 17 [2318, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_0_a5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 12 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 3815).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 3815).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 0 3815).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 3815).shape (helperCutoff 0 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 3815 5 643729 12 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_0_a6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 6 ≤ jetDegree G) (wd : 772475 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 7 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 3815).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 3815).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 0 3815).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 3815).shape (helperCutoff 0 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 3815 6 772475 7 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_0_a7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 7 ≤ jetDegree G) (wd : 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 3815).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 3815).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 0 3815).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 3815).shape (helperCutoff 0 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 3815 7 901221 1 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_1_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 25 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 4445).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4445).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 1 4445).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4445).shape (helperCutoff 1 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4445 2 257491 25 [2298, 2312, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_1_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 21 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 4445).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4445).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 1 4445).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4445).shape (helperCutoff 1 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4445 3 386237 21 [2306, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_1_a4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 17 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 4445).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4445).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 1 4445).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4445).shape (helperCutoff 1 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4445 4 514983 17 [2318, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_1_a5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 12 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 4445).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4445).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 1 4445).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4445).shape (helperCutoff 1 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4445 5 643729 12 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_1_a6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 6 ≤ jetDegree G) (wd : 772475 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 7 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 4445).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4445).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 1 4445).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4445).shape (helperCutoff 1 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4445 6 772475 7 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_1_a7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 7 ≤ jetDegree G) (wd : 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 4445).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4445).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 1 4445).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4445).shape (helperCutoff 1 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4445 7 901221 1 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_2_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 25 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 5835).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 5835).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 5835).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 5835).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 5835 2 257491 25 [2298, 2311, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_2_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 21 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 5835).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 5835).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 5835).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 5835).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 5835 3 386237 21 [2304, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_2_a4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 17 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 5835).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 5835).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 5835).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 5835).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 5835 4 514983 17 [2316, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_2_a5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 12 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 5835).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 5835).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 5835).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 5835).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 5835 5 643729 12 [2324, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_2_a6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 6 ≤ jetDegree G) (wd : 772475 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 7 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 5835).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 5835).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 5835).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 5835).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 5835 6 772475 7 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_2_a7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 7 ≤ jetDegree G) (wd : 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 5835).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 5835).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 5835).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 5835).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 5835 7 901221 1 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_3_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 25 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 11620).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11620).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 11620).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11620).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11620 2 257491 25 [2298, 2310, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_3_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 21 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 11620).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11620).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 11620).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11620).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11620 3 386237 21 [2295, 2298, 2307, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_3_a4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 17 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 11620).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11620).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 11620).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11620).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11620 4 514983 17 [2297, 2306, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_3_a5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 12 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 11620).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11620).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 11620).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11620).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11620 5 643729 12 [2295, 2298, 2307, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_3_a6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 6 ≤ jetDegree G) (wd : 772475 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 7 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 11620).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11620).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 11620).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11620).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11620 6 772475 7 [2298, 2310, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_3_a7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 7 ≤ jetDegree G) (wd : 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 11620).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11620).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 11620).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11620).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11620 7 901221 1 [2300, 2318, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_4_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 25 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 25380).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 25380).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 25380).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 25380).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 25380 2 257491 25 [2298, 2309, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_4_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 21 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 25380).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 25380).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 25380).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 25380).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 25380 3 386237 21 [2300, 2317, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_4_a4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 17 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 25380).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 25380).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 25380).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 25380).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 25380 4 514983 17 [2306, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_4_a5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 12 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 25380).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 25380).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 25380).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 25380).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 25380 5 643729 12 [2309, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_4_a6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 6 ≤ jetDegree G) (wd : 772475 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 7 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 25380).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 25380).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 25380).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 25380).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 25380 6 772475 7 [2317, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_24_4_a7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 7 ≤ jetDegree G) (wd : 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 25380).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 25380).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 25380).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 25380).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 25380 7 901221 1 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_26_2_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 26 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 5750).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 5750).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 5750).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 5750).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 5750 2 257491 26 [2298, 2311, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_26_2_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 23 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 5750).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 5750).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 5750).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 5750).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 5750 3 386237 23 [2313, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_26_2_a4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 18 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 5750).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 5750).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 5750).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 5750).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 5750 4 514983 18 [2314, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_26_2_a5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 14 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 5750).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 5750).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 5750).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 5750).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 5750 5 643729 14 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_26_2_a6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 6 ≤ jetDegree G) (wd : 772475 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 9 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 5750).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 5750).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 5750).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 5750).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 5750 6 772475 9 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_26_2_a7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 7 ≤ jetDegree G) (wd : 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 3 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 5750).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 5750).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 5750).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 5750).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 5750 7 901221 3 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_26_3_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 26 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 11460).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11460).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 11460).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11460).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11460 2 257491 26 [2298, 2310, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_26_3_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 23 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 11460).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11460).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 11460).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11460).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11460 3 386237 23 [2304, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_26_3_a4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 18 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 11460).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11460).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 11460).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11460).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11460 4 514983 18 [2295, 2298, 2307, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_26_3_a5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 14 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 11460).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11460).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 11460).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11460).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11460 5 643729 14 [2300, 2318, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_26_3_a6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 6 ≤ jetDegree G) (wd : 772475 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 9 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 11460).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11460).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 11460).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11460).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11460 6 772475 9 [2302, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_26_3_a7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 7 ≤ jetDegree G) (wd : 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 3 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 11460).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11460).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 11460).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11460).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11460 7 901221 3 [2303, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_26_4_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 26 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 25010).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 25010).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 25010).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 25010).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 25010 2 257491 26 [2298, 2309, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_26_4_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 23 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 25010).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 25010).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 25010).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 25010).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 25010 3 386237 23 [2308, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_26_4_a4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 18 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 25010).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 25010).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 25010).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 25010).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 25010 4 514983 18 [2304, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_26_4_a5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 14 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 25010).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 25010).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 25010).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 25010).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 25010 5 643729 14 [2314, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_26_4_a6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 6 ≤ jetDegree G) (wd : 772475 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 9 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 25010).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 25010).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 25010).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 25010).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 25010 6 772475 9 [2321, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_26_4_a7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 7 ≤ jetDegree G) (wd : 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 3 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 25010).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 25010).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 25010).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 25010).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 25010 7 901221 3 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s9_0_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 9 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 4410).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 4410).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 0 4410).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 4410).shape (helperCutoff 0 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 4410 3 386237 9 [2303, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s9_1_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 9 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 5200).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 5200).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 1 5200).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 5200).shape (helperCutoff 1 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 5200 3 386237 9 [2302, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s9_2_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 9 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 6820).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 6820).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 6820).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 6820).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 6820 3 386237 9 [2303, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s9_3_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 9 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 13580).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 13580).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 13580).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 13580).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 13580 3 386237 9 [2302, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s9_4_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 9 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 29770).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 29770).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 29770).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 29770).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 29770 3 386237 9 [2302, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s12_0_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 12 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 4250).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 4250).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 0 4250).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 4250).shape (helperCutoff 0 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 4250 3 386237 12 [2302, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s12_1_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 12 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 5000).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 5000).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 1 5000).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 5000).shape (helperCutoff 1 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 5000 3 386237 12 [2302, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s12_2_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 12 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 6560).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 6560).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 6560).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 6560).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 6560 3 386237 12 [2303, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s12_3_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 12 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 13090).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 13090).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 13090).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 13090).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 13090 3 386237 12 [2302, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s12_4_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 12 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 28640).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 28640).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 28640).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 28640).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 28640 3 386237 12 [2302, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s15_0_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 15 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 4100).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 4100).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 0 4100).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 4100).shape (helperCutoff 0 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 4100 3 386237 15 [2303, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s15_1_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 15 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 4800).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4800).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 1 4800).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4800).shape (helperCutoff 1 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4800 3 386237 15 [2302, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s15_2_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 15 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 6300).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 6300).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 6300).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 6300).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 6300 3 386237 15 [2302, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s15_3_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 15 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 12620).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 12620).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 12620).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 12620).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 12620 3 386237 15 [2302, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s15_4_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 15 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 27540).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 27540).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 27540).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 27540).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 27540 3 386237 15 [2302, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a2s25_0_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 23 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 3950).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 3950).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 0 3950).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 3950).shape (helperCutoff 0 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 3950 2 257491 23 [2303, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a2s25_0_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 18 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 3950).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 3950).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 0 3950).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 3950).shape (helperCutoff 0 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 3950 3 386237 18 [2303, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a2s25_1_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 23 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 4620).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4620).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 1 4620).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4620).shape (helperCutoff 1 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4620 2 257491 23 [2304, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a2s25_1_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 18 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 4620).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4620).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 1 4620).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4620).shape (helperCutoff 1 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4620 3 386237 18 [2304, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a2s25_2_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 23 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 6080).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 6080).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 6080).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 6080).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 6080 2 257491 23 [2305, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a2s25_2_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 18 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 6080).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 6080).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 2 6080).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 6080).shape (helperCutoff 2 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 6080 3 386237 18 [2305, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a2s25_3_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 23 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 12050).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 12050).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 12050).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 12050).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 12050 2 257491 23 [2305, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a2s25_3_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 18 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 12050).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 12050).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 3 12050).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 12050).shape (helperCutoff 3 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 12050 3 386237 18 [2295, 2298, 2307, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a2s25_4_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 23 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 26500).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 26500).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 26500).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 26500).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 26500 2 257491 23 [2307, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a2s25_4_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 18 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 26500).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 26500).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂, PrefixRows.Common (evaluated Crt word (bankAt 4 26500).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 26500).shape (helperCutoff 4 h)) Q₂ → IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 26500 3 386237 18 [2302, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

/-! ### 3. Shared SOLO Bank Shapes (12 `BankOK` Proofs) -/

abbrev bankS2_0 (u : ℕ) : P1_7.Bank := ⟨⟨1600,2223,499,u⟩,126442995712000,690727003671⟩
theorem bankS2_0_ok (u : ℕ) : P3_7_1.BankOK (bankS2_0 u) :=
  bank_ok 1600 2223 499 u 126442995712000 690727003671 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS2_1 (u : ℕ) : P1_7.Bank := ⟨⟨3600,5002,1123,u⟩,1438175192416256,17671869262490⟩
theorem bankS2_1_ok (u : ℕ) : P3_7_1.BankOK (bankS2_1 u) :=
  bank_ok 3600 5002 1123 u 1438175192416256 17671869262490 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS2_2 (u : ℕ) : P1_7.Bank := ⟨⟨5000,6947,1560,u⟩,3852256296304640,65730411504809⟩
theorem bankS2_2_ok (u : ℕ) : P3_7_1.BankOK (bankS2_2 u) :=
  bank_ok 5000 6947 1560 u 3852256296304640 65730411504809 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS2_3 (u : ℕ) : P1_7.Bank := ⟨⟨10000,13895,3120,u⟩,30803662922055680,1051303191830487⟩
theorem bankS2_3_ok (u : ℕ) : P3_7_1.BankOK (bankS2_3 u) :=
  bank_ok 10000 13895 3120 u 30803662922055680 1051303191830487 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS2_4 (u : ℕ) : P1_7.Bank := ⟨⟨15000,20842,4680,u⟩,103946178653061120,5320752741464819⟩
theorem bankS2_4_ok (u : ℕ) : P3_7_1.BankOK (bankS2_4 u) :=
  bank_ok 15000 20842 4680 u 103946178653061120 5320752741464819 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS2_5 (u : ℕ) : P1_7.Bank := ⟨⟨22000,30569,6864,u⟩,327913853482434560,24619394807396392⟩
theorem bankS2_5_ok (u : ℕ) : P3_7_1.BankOK (bankS2_5 u) :=
  bank_ok 22000 30569 6864 u 327913853482434560 24619394807396392 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS3_0 (u : ℕ) : P1_7.Bank := ⟨⟨1200,1669,366,u⟩,52501327642624,215795999824⟩
theorem bankS3_0_ok (u : ℕ) : P3_7_1.BankOK (bankS3_0 u) :=
  bank_ok 1200 1669 366 u 52501327642624 215795999824 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS3_1 (u : ℕ) : P1_7.Bank := ⟨⟨2500,3476,762,u⟩,473522575769600,4048449491374⟩
theorem bankS3_1_ok (u : ℕ) : P3_7_1.BankOK (bankS3_1 u) :=
  bank_ok 2500 3476 762 u 473522575769600 4048449491374 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS3_2 (u : ℕ) : P1_7.Bank := ⟨⟨5000,6952,1525,u⟩,3786485471641600,64730258959759⟩
theorem bankS3_2_ok (u : ℕ) : P3_7_1.BankOK (bankS3_2 u) :=
  bank_ok 5000 6952 1525 u 3786485471641600 64730258959759 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS3_3 (u : ℕ) : P1_7.Bank := ⟨⟨10000,13905,3050,u⟩,30277552943923200,1035300083288116⟩
theorem bankS3_3_ok (u : ℕ) : P3_7_1.BankOK (bankS3_3 u) :=
  bank_ok 10000 13905 3050 u 30277552943923200 1035300083288116 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS3_4 (u : ℕ) : P1_7.Bank := ⟨⟨18000,25029,5490,u⟩,176541548665896960,10865255917025424⟩
theorem bankS3_4_ok (u : ℕ) : P3_7_1.BankOK (bankS3_4 u) :=
  bank_ok 18000 25029 5490 u 176541548665896960 10865255917025424 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS3_5 (u : ℕ) : P1_7.Bank := ⟨⟨26000,36153,7930,u⟩,532003293522821120,47293188339362755⟩
theorem bankS3_5_ok (u : ℕ) : P3_7_1.BankOK (bankS3_5 u) :=
  bank_ok 26000 36153 7930 u 532003293522821120 47293188339362755 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-! ### 4. Certified SOLO Ladder Stages & High-Reserve Finishers -/

private def req_a2_29_s0 : Request := ⟨bankS2_0 15100, 0, 2, 1, 305888, 29⟩
theorem av_a2_29_s0 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 305888 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 29 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_0 15100).shape (Lower6960.HelperSource.cutoffCount (bankS2_0 15100).shape 179720 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_29_s0 [2295, 2297, 2303, 2321, 2325] (bankS2_0_ok 15100) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a2_29_s1 : Request := ⟨bankS2_1 32259, 10, 2, 1, 305888, 29⟩
theorem av_a2_29_s1 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 305888 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 29 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_1 32259).shape (Lower6960.HelperSource.cutoffCount (bankS2_1 32259).shape 179720 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_29_s1 [2295, 2297, 2303, 2320, 2325] (bankS2_1_ok 32259) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a2_29_s2 : Request := ⟨bankS2_2 48773, 25, 2, 1, 305888, 29⟩
theorem av_a2_29_s2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 305888 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 29 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_2 48773).shape (Lower6960.HelperSource.cutoffCount (bankS2_2 48773).shape 179720 h 25 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_29_s2 [2295, 2297, 2303, 2320, 2325] (bankS2_2_ok 48773) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a2_29_s3 : Request := ⟨bankS2_3 100756, 65, 2, 1, 305888, 29⟩
theorem av_a2_29_s3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 305888 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 29 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_3 100756).shape (Lower6960.HelperSource.cutoffCount (bankS2_3 100756).shape 179720 h 65 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_29_s3 [2295, 2297, 2303, 2320, 2325] (bankS2_3_ok 100756) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a2_29_s4 : Request := ⟨bankS2_4 157255, 110, 2, 1, 305888, 29⟩
theorem av_a2_29_s4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 305888 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 29 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_4 157255).shape (Lower6960.HelperSource.cutoffCount (bankS2_4 157255).shape 179720 h 110 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_29_s4 [2295, 2297, 2303, 2320, 2325] (bankS2_4_ok 157255) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a2_29_s5 : Request := ⟨bankS2_5 239438, 175, 2, 1, 305888, 29⟩
theorem av_a2_29_s5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 305888 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 29 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_5 239438).shape (Lower6960.HelperSource.cutoffCount (bankS2_5 239438).shape 179720 h 175 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_29_s5 [2295, 2297, 2303, 2320, 2325] (bankS2_5_ok 239438) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_1_s0 : Request := ⟨bankS3_0 104631, 0, 3, 1, 386237, 1⟩
theorem av_a3_1_s0 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 104631).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 104631).shape 179720 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s0 [2295, 2298, 2307, 2325] (bankS3_0_ok 104631) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_1_s1 : Request := ⟨bankS3_1 198072, 10, 3, 1, 386237, 1⟩
theorem av_a3_1_s1 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 198072).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 198072).shape 179720 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s1 [2295, 2297, 2303, 2321, 2325] (bankS3_1_ok 198072) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_1_s2 : Request := ⟨bankS3_2 456905, 35, 3, 1, 386237, 1⟩
theorem av_a3_1_s2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 456905).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 456905).shape 179720 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s2 [2295, 2297, 2303, 2320, 2325] (bankS3_2_ok 456905) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_1_s3 : Request := ⟨bankS3_3 988596, 85, 3, 1, 386237, 1⟩
theorem av_a3_1_s3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 988596).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 988596).shape 179720 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s3 [2295, 2297, 2303, 2320, 2325] (bankS3_3_ok 988596) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_1_s4 : Request := ⟨bankS3_4 1589160, 150, 3, 1, 386237, 1⟩
theorem av_a3_1_s4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 1589160).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1589160).shape 179720 h 150 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s4 [2295, 2297, 2303, 2320, 2325] (bankS3_4_ok 1589160) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_6_s0 : Request := ⟨bankS3_0 83446, 0, 3, 1, 386237, 6⟩
theorem av_a3_6_s0 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 6 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 83446).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 83446).shape 179720 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_6_s0 [2295, 2298, 2307, 2325] (bankS3_0_ok 83446) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_6_s1 : Request := ⟨bankS3_1 158067, 10, 3, 1, 386237, 6⟩
theorem av_a3_6_s1 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 6 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 158067).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 158067).shape 179720 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_6_s1 [2295, 2297, 2303, 2321, 2325] (bankS3_1_ok 158067) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_6_s2 : Request := ⟨bankS3_2 364496, 35, 3, 1, 386237, 6⟩
theorem av_a3_6_s2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 6 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 364496).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 364496).shape 179720 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_6_s2 [2295, 2297, 2303, 2320, 2325] (bankS3_2_ok 364496) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_6_s3 : Request := ⟨bankS3_3 788661, 85, 3, 1, 386237, 6⟩
theorem av_a3_6_s3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 6 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 788661).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 788661).shape 179720 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_6_s3 [2295, 2297, 2303, 2320, 2325] (bankS3_3_ok 788661) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_6_s4 : Request := ⟨bankS3_4 1557297, 170, 3, 1, 386237, 6⟩
theorem av_a3_6_s4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 6 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 1557297).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1557297).shape 179720 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_6_s4 [2295, 2297, 2303, 2320, 2325] (bankS3_4_ok 1557297) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_9_s0 : Request := ⟨bankS3_0 70898, 0, 3, 1, 386237, 9⟩
theorem av_a3_9_s0 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 70898).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 70898).shape 179720 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_9_s0 [2295, 2298, 2307, 2325] (bankS3_0_ok 70898) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_9_s1 : Request := ⟨bankS3_1 134402, 10, 3, 1, 386237, 9⟩
theorem av_a3_9_s1 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 134402).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 134402).shape 179720 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_9_s1 [2295, 2297, 2303, 2321, 2325] (bankS3_1_ok 134402) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_9_s2 : Request := ⟨bankS3_2 309728, 35, 3, 1, 386237, 9⟩
theorem av_a3_9_s2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 309728).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 309728).shape 179720 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_9_s2 [2295, 2297, 2303, 2320, 2325] (bankS3_2_ok 309728) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_9_s3 : Request := ⟨bankS3_3 738999, 90, 3, 1, 386237, 9⟩
theorem av_a3_9_s3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 738999).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 738999).shape 179720 h 90 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_9_s3 [2295, 2297, 2303, 2320, 2325] (bankS3_3_ok 738999) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_9_s4 : Request := ⟨bankS3_4 1595079, 185, 3, 1, 386237, 9⟩
theorem av_a3_9_s4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 1595079).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1595079).shape 179720 h 185 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_9_s4 [2295, 2297, 2303, 2320, 2325] (bankS3_4_ok 1595079) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_12_s0 : Request := ⟨bankS3_0 58565, 0, 3, 1, 386237, 12⟩
theorem av_a3_12_s0 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 12 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 58565).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 58565).shape 179720 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_12_s0 [2295, 2298, 2307, 2325] (bankS3_0_ok 58565) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_12_s1 : Request := ⟨bankS3_1 111181, 10, 3, 1, 386237, 12⟩
theorem av_a3_12_s1 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 12 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 111181).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 111181).shape 179720 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_12_s1 [2295, 2297, 2303, 2321, 2325] (bankS3_1_ok 111181) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_12_s2 : Request := ⟨bankS3_2 255854, 35, 3, 1, 386237, 12⟩
theorem av_a3_12_s2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 12 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 255854).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 255854).shape 179720 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_12_s2 [2295, 2297, 2303, 2320, 2325] (bankS3_2_ok 255854) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_12_s3 : Request := ⟨bankS3_3 609710, 90, 3, 1, 386237, 12⟩
theorem av_a3_12_s3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 12 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 609710).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 609710).shape 179720 h 90 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_12_s3 [2295, 2297, 2303, 2320, 2325] (bankS3_3_ok 609710) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_12_s4 : Request := ⟨bankS3_4 1314495, 185, 3, 1, 386237, 12⟩
theorem av_a3_12_s4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 12 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 1314495).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1314495).shape 179720 h 185 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_12_s4 [2295, 2297, 2303, 2320, 2325] (bankS3_4_ok 1314495) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_14_s0 : Request := ⟨bankS3_0 50537, 0, 3, 1, 386237, 14⟩
theorem av_a3_14_s0 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 14 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 50537).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 50537).shape 179720 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_14_s0 [2295, 2298, 2307, 2325] (bankS3_0_ok 50537) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_14_s1 : Request := ⟨bankS3_1 96097, 10, 3, 1, 386237, 14⟩
theorem av_a3_14_s1 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 14 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 96097).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 96097).shape 179720 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_14_s1 [2295, 2297, 2303, 2321, 2325] (bankS3_1_ok 96097) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_14_s2 : Request := ⟨bankS3_2 220741, 35, 3, 1, 386237, 14⟩
theorem av_a3_14_s2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 14 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 220741).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 220741).shape 179720 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_14_s2 [2295, 2297, 2303, 2320, 2325] (bankS3_2_ok 220741) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_14_s3 : Request := ⟨bankS3_3 525141, 90, 3, 1, 386237, 14⟩
theorem av_a3_14_s3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 14 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 525141).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 525141).shape 179720 h 90 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_14_s3 [2295, 2297, 2303, 2320, 2325] (bankS3_3_ok 525141) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_14_s4 : Request := ⟨bankS3_4 1130394, 185, 3, 1, 386237, 14⟩
theorem av_a3_14_s4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 14 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 1130394).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1130394).shape 179720 h 185 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_14_s4 [2295, 2297, 2303, 2320, 2325] (bankS3_4_ok 1130394) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_15_s0 : Request := ⟨bankS3_0 46608, 0, 3, 1, 386237, 15⟩
theorem av_a3_15_s0 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 15 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 46608).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 46608).shape 179720 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_15_s0 [2295, 2298, 2307, 2325] (bankS3_0_ok 46608) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_15_s1 : Request := ⟨bankS3_1 88728, 10, 3, 1, 386237, 15⟩
theorem av_a3_15_s1 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 15 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 88728).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 88728).shape 179720 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_15_s1 [2295, 2297, 2303, 2321, 2325] (bankS3_1_ok 88728) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_15_s2 : Request := ⟨bankS3_2 203539, 35, 3, 1, 386237, 15⟩
theorem av_a3_15_s2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 15 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 203539).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 203539).shape 179720 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_15_s2 [2295, 2297, 2303, 2320, 2325] (bankS3_2_ok 203539) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_15_s3 : Request := ⟨bankS3_3 483581, 90, 3, 1, 386237, 15⟩
theorem av_a3_15_s3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 15 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 483581).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 483581).shape 179720 h 90 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_15_s3 [2295, 2297, 2303, 2320, 2325] (bankS3_3_ok 483581) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_15_s4 : Request := ⟨bankS3_4 1039673, 185, 3, 1, 386237, 15⟩
theorem av_a3_15_s4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 15 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 1039673).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1039673).shape 179720 h 185 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_15_s4 [2295, 2297, 2303, 2320, 2325] (bankS3_4_ok 1039673) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_17_s0 : Request := ⟨bankS3_0 38994, 0, 3, 1, 386237, 17⟩
theorem av_a3_17_s0 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 17 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 38994).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 38994).shape 179720 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_17_s0 [2295, 2298, 2307, 2325] (bankS3_0_ok 38994) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_17_s1 : Request := ⟨bankS3_1 74483, 10, 3, 1, 386237, 17⟩
theorem av_a3_17_s1 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 17 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 74483).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 74483).shape 179720 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_17_s1 [2295, 2297, 2303, 2321, 2325] (bankS3_1_ok 74483) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_17_s2 : Request := ⟨bankS3_2 170157, 35, 3, 1, 386237, 17⟩
theorem av_a3_17_s2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 17 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 170157).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 170157).shape 179720 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_17_s2 [2295, 2297, 2303, 2320, 2325] (bankS3_2_ok 170157) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_17_s3 : Request := ⟨bankS3_3 402573, 90, 3, 1, 386237, 17⟩
theorem av_a3_17_s3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 17 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 402573).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 402573).shape 179720 h 90 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_17_s3 [2295, 2297, 2303, 2320, 2325] (bankS3_3_ok 402573) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_17_s4 : Request := ⟨bankS3_4 862153, 185, 3, 1, 386237, 17⟩
theorem av_a3_17_s4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 17 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 862153).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 862153).shape 179720 h 185 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_17_s4 [2295, 2297, 2303, 2320, 2325] (bankS3_4_ok 862153) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_18_s0 : Request := ⟨bankS3_0 35351, 0, 3, 1, 386237, 18⟩
theorem av_a3_18_s0 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 18 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 35351).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 35351).shape 179720 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s0 [2295, 2298, 2307, 2325] (bankS3_0_ok 35351) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_18_s1 : Request := ⟨bankS3_1 67688, 10, 3, 1, 386237, 18⟩
theorem av_a3_18_s1 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 18 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 67688).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 67688).shape 179720 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s1 [2295, 2297, 2303, 2321, 2325] (bankS3_1_ok 67688) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_18_s2 : Request := ⟨bankS3_2 154155, 35, 3, 1, 386237, 18⟩
theorem av_a3_18_s2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 18 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 154155).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 154155).shape 179720 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s2 [2295, 2297, 2303, 2320, 2325] (bankS3_2_ok 154155) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_18_s3 : Request := ⟨bankS3_3 363520, 90, 3, 1, 386237, 18⟩
theorem av_a3_18_s3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 18 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 363520).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 363520).shape 179720 h 90 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s3 [2295, 2297, 2303, 2320, 2325] (bankS3_3_ok 363520) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_18_s4 : Request := ⟨bankS3_4 776130, 185, 3, 1, 386237, 18⟩
theorem av_a3_18_s4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 18 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 776130).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 776130).shape 179720 h 185 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s4 [2295, 2297, 2303, 2320, 2325] (bankS3_4_ok 776130) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_20_s0 : Request := ⟨bankS3_0 28544, 0, 3, 1, 386237, 20⟩
theorem av_a3_20_s0 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 20 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 28544).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 28544).shape 179720 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_20_s0 [2295, 2298, 2307, 2325] (bankS3_0_ok 28544) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_20_s1 : Request := ⟨bankS3_1 55035, 10, 3, 1, 386237, 20⟩
theorem av_a3_20_s1 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 20 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 55035).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 55035).shape 179720 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_20_s1 [2295, 2297, 2303, 2321, 2325] (bankS3_1_ok 55035) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_20_s2 : Request := ⟨bankS3_2 124174, 35, 3, 1, 386237, 20⟩
theorem av_a3_20_s2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 20 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 124174).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 124174).shape 179720 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_20_s2 [2295, 2297, 2303, 2320, 2325] (bankS3_2_ok 124174) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_20_s3 : Request := ⟨bankS3_3 289796, 90, 3, 1, 386237, 20⟩
theorem av_a3_20_s3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 20 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 289796).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 289796).shape 179720 h 90 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_20_s3 [2295, 2297, 2303, 2320, 2325] (bankS3_3_ok 289796) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_20_s4 : Request := ⟨bankS3_4 612590, 185, 3, 1, 386237, 20⟩
theorem av_a3_20_s4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 20 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 612590).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 612590).shape 179720 h 185 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_20_s4 [2295, 2297, 2303, 2320, 2325] (bankS3_4_ok 612590) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_22_s0 : Request := ⟨bankS3_0 22634, 0, 3, 1, 386237, 22⟩
theorem av_a3_22_s0 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 22 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 22634).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 22634).shape 179720 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_22_s0 [2295, 2298, 2307, 2325] (bankS3_0_ok 22634) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_22_s1 : Request := ⟨bankS3_1 44098, 10, 3, 1, 386237, 22⟩
theorem av_a3_22_s1 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 22 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 44098).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 44098).shape 179720 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_22_s1 [2295, 2297, 2303, 2321, 2325] (bankS3_1_ok 44098) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_22_s2 : Request := ⟨bankS3_2 136347, 45, 3, 1, 386237, 22⟩
theorem av_a3_22_s2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 22 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 136347).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 136347).shape 179720 h 45 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_22_s2 [2295, 2297, 2303, 2320, 2325] (bankS3_2_ok 136347) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_22_s3 : Request := ⟨bankS3_3 496775, 120, 3, 1, 386237, 22⟩
theorem av_a3_22_s3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 22 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 496775).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 496775).shape 179720 h 120 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_22_s3 [2295, 2297, 2303, 2320, 2325] (bankS3_3_ok 496775) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_22_s4 : Request := ⟨bankS3_4 802052, 220, 3, 1, 386237, 22⟩
theorem av_a3_22_s4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 22 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 802052).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 802052).shape 179720 h 220 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_22_s4 [2295, 2297, 2303, 2320, 2325] (bankS3_4_ok 802052) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a3_22_s5 : Request := ⟨bankS3_5 866840, 300, 3, 1, 386237, 22⟩
theorem av_a3_22_s5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 22 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 866840).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 866840).shape 179720 h 300 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_22_s5 [2295, 2297, 2303, 2320, 2325] (bankS3_5_ok 866840) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a4_1_s0 : Request := ⟨bankS3_0 34237, 0, 4, 1, 514983, 1⟩
theorem av_a4_1_s0 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 34237).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 34237).shape 179720 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s0 [2295, 2298, 2307, 2325] (bankS3_0_ok 34237) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a4_1_s1 : Request := ⟨bankS3_1 87358, 20, 4, 1, 514983, 1⟩
theorem av_a4_1_s1 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 87358).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 87358).shape 179720 h 20 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s1 [2295, 2297, 2303, 2321, 2325] (bankS3_1_ok 87358) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a4_1_s2 : Request := ⟨bankS3_2 199342, 60, 4, 1, 514983, 1⟩
theorem av_a4_1_s2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 199342).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 199342).shape 179720 h 60 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s2 [2295, 2297, 2303, 2320, 2325] (bankS3_2_ok 199342) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a4_1_s3 : Request := ⟨bankS3_3 447149, 145, 4, 1, 514983, 1⟩
theorem av_a4_1_s3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 447149).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 447149).shape 179720 h 145 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s3 [2295, 2297, 2303, 2320, 2325] (bankS3_3_ok 447149) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a4_1_s4 : Request := ⟨bankS3_4 737768, 250, 4, 1, 514983, 1⟩
theorem av_a4_1_s4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 737768).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 737768).shape 179720 h 250 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s4 [2295, 2297, 2303, 2320, 2325] (bankS3_4_ok 737768) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a4_10_s0 : Request := ⟨bankS3_0 24352, 0, 4, 1, 514983, 10⟩
theorem av_a4_10_s0 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 10 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 24352).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 24352).shape 179720 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_10_s0 [2295, 2298, 2307, 2325] (bankS3_0_ok 24352) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a4_10_s1 : Request := ⟨bankS3_1 62002, 20, 4, 1, 514983, 10⟩
theorem av_a4_10_s1 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 10 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 62002).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 62002).shape 179720 h 20 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_10_s1 [2295, 2297, 2303, 2321, 2325] (bankS3_1_ok 62002) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a4_10_s2 : Request := ⟨bankS3_2 141261, 60, 4, 1, 514983, 10⟩
theorem av_a4_10_s2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 10 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 141261).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 141261).shape 179720 h 60 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_10_s2 [2295, 2297, 2303, 2320, 2325] (bankS3_2_ok 141261) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a4_10_s3 : Request := ⟨bankS3_3 316566, 145, 4, 1, 514983, 10⟩
theorem av_a4_10_s3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 10 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 316566).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 316566).shape 179720 h 145 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_10_s3 [2295, 2297, 2303, 2320, 2325] (bankS3_3_ok 316566) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a4_10_s4 : Request := ⟨bankS3_4 584883, 275, 4, 1, 514983, 10⟩
theorem av_a4_10_s4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 10 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 584883).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 584883).shape 179720 h 275 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_10_s4 [2295, 2297, 2303, 2320, 2325] (bankS3_4_ok 584883) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a4_10_s5 : Request := ⟨bankS3_5 788006, 380, 4, 1, 514983, 10⟩
theorem av_a4_10_s5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 10 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 788006).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 788006).shape 179720 h 380 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_10_s5 [2295, 2297, 2303, 2320, 2325] (bankS3_5_ok 788006) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a5_1_s0 : Request := ⟨bankS3_0 20627, 0, 5, 1, 643729, 1⟩
theorem av_a5_1_s0 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 20627).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 20627).shape 179720 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s0 [2295, 2298, 2307, 2325] (bankS3_0_ok 20627) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a5_1_s1 : Request := ⟨bankS3_1 48312, 20, 5, 1, 643729, 1⟩
theorem av_a5_1_s1 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 48312).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 48312).shape 179720 h 20 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s1 [2295, 2297, 2303, 2321, 2325] (bankS3_1_ok 48312) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a5_1_s2 : Request := ⟨bankS3_2 107799, 65, 5, 1, 643729, 1⟩
theorem av_a5_1_s2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 107799).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 107799).shape 179720 h 65 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s2 [2295, 2297, 2303, 2320, 2325] (bankS3_2_ok 107799) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a5_1_s3 : Request := ⟨bankS3_3 239229, 165, 5, 1, 643729, 1⟩
theorem av_a5_1_s3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 239229).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 239229).shape 179720 h 165 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s3 [2295, 2297, 2303, 2320, 2325] (bankS3_3_ok 239229) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a5_1_s4 : Request := ⟨bankS3_4 424900, 300, 5, 1, 643729, 1⟩
theorem av_a5_1_s4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 424900).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 424900).shape 179720 h 300 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s4 [2295, 2297, 2303, 2320, 2325] (bankS3_4_ok 424900) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_a5_1_s5 : Request := ⟨bankS3_5 595547, 420, 5, 1, 643729, 1⟩
theorem av_a5_1_s5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 595547).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 595547).shape 179720 h 420 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s5 [2295, 2297, 2303, 2320, 2325] (bankS3_5_ok 595547) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_fin_a2_27 : Request := ⟨bankS2_5 309122, 155, 2, 1, 306219, 27⟩
theorem av_fin_a2_27 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 306219 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 27 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_5 309122).shape (Lower6960.HelperSource.cutoffCount (bankS2_5 309122).shape 179720 h 155 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_fin_a2_27 [2295, 2297, 2303, 2320, 2325] (bankS2_5_ok 309122) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_fin_a2_28 : Request := ⟨bankS2_5 286981, 175, 2, 1, 306056, 28⟩
theorem av_fin_a2_28 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 306056 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 28 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_5 286981).shape (Lower6960.HelperSource.cutoffCount (bankS2_5 286981).shape 179720 h 175 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_fin_a2_28 [2295, 2297, 2303, 2320, 2325] (bankS2_5_ok 286981) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_fin_a3_25 : Request := ⟨bankS3_5 791277, 340, 3, 1, 386237, 25⟩
theorem av_fin_a3_25 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 25 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 791277).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 791277).shape 179720 h 340 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_fin_a3_25 [2295, 2297, 2303, 2320, 2325] (bankS3_5_ok 791277) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_fin_a3_28 : Request := ⟨bankS3_5 409079, 340, 3, 1, 386237, 28⟩
theorem av_fin_a3_28 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 28 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 409079).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 409079).shape 179720 h 340 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_fin_a3_28 [2295, 2297, 2303, 2320, 2325] (bankS3_5_ok 409079) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_fin_a3_31 : Request := ⟨bankS3_4 240494, 270, 3, 1, 386237, 31⟩
theorem av_fin_a3_31 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 240494).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 240494).shape 179720 h 270 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_fin_a3_31 [2295, 2297, 2303, 2320, 2325] (bankS3_4_ok 240494) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

end
end Koala6971.Band2295.RescueSrc

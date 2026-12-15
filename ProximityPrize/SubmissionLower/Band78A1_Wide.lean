import ProximityPrize.SubmissionLower.Band78A1_WideData
import ProximityPrize.SubmissionLower.Band94_RescueGeometry
import ProximityPrize.SubmissionLower.Band78_ShaveS2Weighted
import ProximityPrize.SubmissionLower.Band78_RescueCore
import ProximityPrize.SubmissionLower.NativeAffineShave6978

set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

/- Band window retarget (decision (a), in place): free rows and `affine_roots_k` are at
`A = 179594`, overhead ≤ 2500, `d = 133571 = 131071 + 2500`. `affineFeeOf` is unchanged because
`tightAffineFee 179594 133571 cap` is still below it (slack ≈ 1.2e14 per helper). The terminal block
(`TerminalPass`/`SurfacePass`/`terminal_failure`) is at 179594 too, matching the in-place
retarget of `Band78_RescueCore` (rotation 6). -/

namespace Koala6978.Band78A1.Wide
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open Koala6978.Band78A1.WideData
open Koala6978.ShaveS2Core (squareBox)
open Koala6978.ShaveS2Weighted (rect_nonzero_of_even_simplex)
open Koala6978.NativeAffineShave (tightAffineFee price_floor_tight)
open K1 (I K p)
open K1_14 (L Shape Jet atX graphEval jetAt)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface)
open Far6969RescueGeometry594 (Model Family)
open scoped Classical

private theorem free_rect_row {first r : ℕ} {b : P1_7.Bank}
    (cert : Research6969.TransitionSources594.Free first r b)
    (hUeven : b.shape.U % 2 = 0)
    {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (hh : 0 < h) (lo : first ≤ h) (hi : h ≤ 131070) :
    ∃ P ∈ KoalaRect.rectEvaluated Crt word b.shape
        (Lower6960.HelperSource.cutoffCount b.shape 179594 h r - 1) (squareBox b.shape.U), P ≠ 0 := by
  have width := Lower6960.HelperSource.width_at_height _ _ _ _ _ lo (by omega) cert.reserve_fit cert.width
  have before := cert.narrow.trans_le (Nat.sub_le_sub_left (Nat.le_succ first) _)
  have pos := cert.positive
  have grow := cert.grows
  rw [Research6969.TransitionArithmetic594.value_eq _ _ (Nat.succ_pos _) before] at pos
  rw [Research6969.TransitionArithmetic594.value_eq _ _ (Nat.succ_pos _) before,
      Research6969.TransitionArithmetic594.value_eq _ _ (Nat.succ_pos _) cert.narrow] at grow
  have gain := Lower6960.HelperSource.surplus_positive b 179594 first h r (b.shape.J + 1) 0 0 lo hi pos grow
  rw [Lower6960.FreeSource.gain_eq_raw _ _ _ _ (by omega)] at gain
  let N := Lower6960.HelperSource.cutoffCount b.shape 179594 h r
  have hw : b.shape.B * (131071 - h) < N := width
  have hs : N - 1 + 1 = N := by omega
  have hraw : K1_14_1.rawWidthCond h b.shape (N - 1) := by
    intro q hq j _
    rw [hs]
    exact (Nat.mul_le_mul_right _ hq).trans (hw.le.trans (Nat.le_add_right N j))
  unfold Lower6960.FreeSource.rawGain at gain
  change P1_7.debit h b < K1_14.triangle b.shape.U * K1_14.shapeSum b.shape (fun q j => N + j - q * (131071 - h)) at gain
  rw [← hs] at gain
  exact rect_nonzero_of_even_simplex hh hi (hi.trans_lt (by decide))
    Crt word b.shape (N - 1) b.nodeRows b.poleMoment hUeven cert.rank.moment.2 hraw
    cert.rank.nodes.le cert.rank.moment.1 gain

theorem free_rect_rows {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2399 ≤ h) (hi : h ≤ 2500) (i : Fin count) :
    ∃ P ∈ KoalaRect.rectEvaluated Crt word (freeShape i) (cutoff h i) (squareBox (freeShape i).U), P ≠ 0 :=
  free_rect_row (free_checked i) (free_U_even i) Crt word ((by decide : 0 < 2399).trans_le lo) lo (hi.trans (by decide))

def TerminalFits (s : Shape) : Prop :=
  0 < s.m ∧ s.B ≤ terminalShape.B ∧ s.J ≤ terminalShape.J ∧ s.U ≤ terminalShape.U
abbrev TerminalPass {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I → L) (J : Ideal Ambient) : Prop :=
  Koala6978.Band78.RescueCore.TerminalPass terminalShape Crt w J
abbrev SurfacePass {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I → L) (q : Surface) : Prop :=
  TerminalBanks.Pass Crt w 179594 terminalShape q

theorem terminal_failure {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I → L)
    {J : Ideal Ambient} (failed : ¬ TerminalPass Crt w J) :
    ∃ (s : Shape) (P : Jet), 0 < s.m ∧ P ∈ evaluated Crt w s (s.m * 179594 - 1) ∧
      RowCaps P terminalShape ∧ toJet P ∉ J :=
  Koala6978.Band78.RescueCore.terminal_failure Crt w failed

def affineCap (k : Fin 5) : ℕ :=
  match k with
  | ⟨0, _⟩ => 70
  | ⟨1, _⟩ => 72
  | ⟨2, _⟩ => 74
  | ⟨3, _⟩ => 72
  | ⟨4, _⟩ => 74

def affineFeeOf (k : Fin 5) : ℕ :=
  match k with
  | ⟨0, _⟩ => 2479398759235015
  | ⟨1, _⟩ => 2619051863063914
  | ⟨2, _⟩ => 2762530962356184
  | ⟨3, _⟩ => 2619051863063914
  | ⟨4, _⟩ => 2762530962356184

theorem affine_roots_k (k : Fin 5) {u deleted} {M : Model u deleted} {Γ T : Finset K}
    (F : Family M Γ) (sub : T ⊆ Γ) (hi : M.overhead.toNat ≤ 2500)
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1) (affine : jetDegree G = 1)
    (width : seedDegree G ≤ affineCap k) (roots : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    T.card ≤ affineFeeOf k := by
  obtain ⟨graph, N, gp, eq, deg⟩ := HelperGraph.of_prime prime slope
  let ev (γ : K) := eval₂RingHom (eval₂RingHom (graphEval (M.label γ)) (atX (F.scalar γ)))
    (atX (F.scalar γ).derivative)
  let q (γ : K) : Surface := ⟨RingHom.ker (ev γ), RingHom.ker_isPrime _⟩
  have own : NativeAffineRows.Owned F T (T.image q) N := by
    intro z hz
    refine ⟨q z, mem_image.mpr ⟨z, hz, rfl⟩, ?_, fun _ h => h⟩
    rw [eq]
    exact roots z hz
  have cap j i : (N.poly.coeff j).coeff i ∈ MvPolynomial.restrictWeightAtMost (fun _ => 1) (affineCap k) := by
    rw [eq]
    apply MvPolynomial.mem_restrictWeightAtMost.mpr
    intro m hm
    rw [← Finsupp.degree_eq_weight_one]
    exact (MvPolynomial.le_totalDegree hm).trans ((K1_14_2_2_2_1.seedDegree_le G (affineCap k)).mp width j i)
  have hle := price_floor_tight F sub N gp (deg.trans affine) (affineCap k) cap (by fin_cases k <;> decide) 133571
    (by omega) (by decide) (by decide) (by decide) own
  have hfee : tightAffineFee 179594 133571 (affineCap k) ≤ affineFeeOf k := by fin_cases k <;> decide +kernel
  exact hle.trans hfee

end
end Koala6978.Band78A1.Wide

import ProximityPrize.SubmissionLower.Band78A1_WideData
import ProximityPrize.SubmissionLower.Band78_ShaveS2Weighted
import ProximityPrize.SubmissionLower.Band78_RescueCore
import ProximityPrize.SubmissionLower.NativeAffineShave6978

set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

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
open Far6969RescueGeometry (Model Family)
open scoped Classical


open Koala6978.ShaveS2Core (axisRowMap axisRowMap_caps)
theorem axis_cap86 {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {s : Shape} {W : ℕ} {b : Fin 2 → ℕ} {P : Jet}
    (hP : P ∈ KoalaRect.rectEvaluated Crt word s W b) (ax : Fin 2) :
    (axisRowMap ax P).degreeOf 0 ≤ b ax :=
  (axisRowMap_caps ax P (u := b ax) (J := P.natDegree)
    (fun j i => KoalaRect.rectEvaluated_axis Crt word hP j i ax) le_rfl).1

theorem free_rect_rows {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2404 ≤ h) (hi : h ≤ 2599) (i : Ext) :
    ∃ P ∈ KoalaRect.rectEvaluated Crt word (allShape i) (allCutoff h i) (axBox i), P ≠ 0 :=
  Oct86.exists_single (ask i) (sideA i) (sideB i) (axOK i).1 (axOK i).2 (axisOf i)
    (by omega) (by omega) Crt word (allOK i) (allWide i lo hi) (allMargin i lo hi)

def TerminalFits (s : Shape) : Prop :=
  0 < s.m ∧ s.B ≤ terminalShape.B ∧ s.J ≤ terminalShape.J ∧ s.U ≤ terminalShape.U
abbrev TerminalPass {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I → L) (J : Ideal Ambient) : Prop :=
  Koala6978.Band78.RescueCore.TerminalPass terminalShape Crt w J
abbrev SurfacePass {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I → L) (q : Surface) : Prop :=
  TerminalBanks.Pass Crt w 179545 terminalShape q

theorem terminal_failure {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I → L)
    {J : Ideal Ambient} (failed : ¬ TerminalPass Crt w J) :
    ∃ (s : Shape) (P : Jet), 0 < s.m ∧ P ∈ evaluated Crt w s (s.m * 179545 - 1) ∧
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
    (F : Family M Γ) (sub : T ⊆ Γ) (hi : M.overhead.toNat ≤ 2599)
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
  have hle := price_floor_tight F sub N gp (deg.trans affine) (affineCap k) cap (by fin_cases k <;> decide) 133670
    (by omega) (by decide) (by decide) (by decide) own
  have hfee : tightAffineFee 179545 133670 (affineCap k) ≤ affineFeeOf k := by fin_cases k <;> decide +kernel
  exact hle.trans hfee

end
end Koala6978.Band78A1.Wide


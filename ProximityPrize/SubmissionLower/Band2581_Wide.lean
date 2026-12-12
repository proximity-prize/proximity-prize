import ProximityPrize.SubmissionLower.Band2581_WideData

set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

namespace Koala6978.Band2581.Wide
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open Koala6978.Band2581.WideData
open K1 (I K p)
open K1_14 (L Shape Jet atX graphEval jetAt)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface)
open Far6969RescueGeometry (Model Family)
open scoped Classical

theorem free_rows {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2581 ≤ h) (hi : h ≤ 2733) (i : Fin count) :
    ∃ P ∈ evaluated Crt word (bank i).shape (cutoff h i), P ≠ 0 :=
  (free_checked i).row Crt word ((by decide : 0 < 2581).trans_le lo) lo (hi.trans (by decide))

def TerminalFits (s : Shape) : Prop :=
  0 < s.m ∧ s.B ≤ terminalShape.B ∧ s.J ≤ terminalShape.J ∧ s.U ≤ terminalShape.U

def TerminalPass {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I → L) (J : Ideal Ambient) : Prop :=
  ∀ s, TerminalFits s → ∀ P ∈ evaluated Crt w s (s.m * 179652 - 1), toJet P ∈ J

theorem terminal_failure {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I → L)
    {J : Ideal Ambient} (failed : ¬ TerminalPass Crt w J) :
    ∃ (s : Shape) (P : Jet), 0 < s.m ∧ P ∈ evaluated Crt w s (s.m * 179652 - 1) ∧
      RowCaps P terminalShape ∧ toJet P ∉ J := by
  classical
  unfold TerminalPass at failed
  push Not at failed
  obtain ⟨s, ⟨sm, sb, sj, su⟩, P, inside, proper⟩ := failed
  refine ⟨s, P, sm, inside, ?_, proper⟩
  intro j i nz
  obtain ⟨b, v, u⟩ := evaluated_shape Crt w inside j i nz
  exact ⟨b.trans sb, v.trans sj, u.trans su⟩

def SurfacePass {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I → L) (q : Surface) : Prop :=
  ∀ s, TerminalFits s → ∀ P ∈ evaluated Crt w s (s.m * 179652 - 1), P ∈ q.asIdeal

abbrev affineFee : ℕ :=
  p * 56 + (3 * (133804 * 56) ^ 2 * (262144 - 133804) ^ 3) / (179652 - 133804) ^ 3

theorem affine_roots {u deleted} {M : Model u deleted} {Γ T : Finset K}
    (F : Family M Γ) (sub : T ⊆ Γ) (hi : M.overhead.toNat ≤ 2733)
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1) (affine : jetDegree G = 1)
    (width : seedDegree G ≤ 56) (roots : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    T.card ≤ affineFee := by
  obtain ⟨graph, N, gp, eq, deg⟩ := HelperGraph.of_prime prime slope
  let ev (γ : K) := eval₂RingHom (eval₂RingHom (graphEval (M.label γ)) (atX (F.scalar γ)))
    (atX (F.scalar γ).derivative)
  let q (γ : K) : Surface := ⟨RingHom.ker (ev γ), RingHom.ker_isPrime _⟩
  have own : NativeAffineRows.Owned F T (T.image q) N := by
    intro z hz
    refine ⟨q z, mem_image.mpr ⟨z, hz, rfl⟩, ?_, fun _ h => h⟩
    rw [eq]
    exact roots z hz
  have cap j i : (N.poly.coeff j).coeff i ∈ MvPolynomial.restrictWeightAtMost (fun _ => 1) 56 := by
    rw [eq]
    apply MvPolynomial.mem_restrictWeightAtMost.mpr
    intro m hm
    rw [← Finsupp.degree_eq_weight_one]
    exact (MvPolynomial.le_totalDegree hm).trans ((K1_14_2_2_2_1.seedDegree_le G 56).mp width j i)
  exact NativeAffineTariff.price_floor F sub N gp (deg.trans affine) 56 (by decide) cap
    (by decide) 133804 (by omega) (by decide) (by decide) (by decide) (by decide) own

end
end Koala6978.Band2581.Wide

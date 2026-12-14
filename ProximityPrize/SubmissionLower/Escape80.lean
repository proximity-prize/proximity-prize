import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Stage80
import ProximityPrize.SubmissionLower.Blocks80
import ProximityPrize.SubmissionLower.Band78_O2SmallCore

namespace Koala6980.Filtration
noncomputable section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option maxSynthPendingDepth 20
set_option backward.isDefEq.respectTransparency false
open Finset Module
open K1 (I K p)
open K1_14 (L FX Seeds Equation Jet triangle)
open K1_14_1 (PoleData CRTLift SeedPoly)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le jetDegree_mul seedDegree_mul)
open Koala6971.Order2
open scoped Polynomial BigOperators Differential
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds

theorem dim_empty (U a s n B J k : ℕ) (top : J < k) :
    dim U a s n B J k = 0 := by
  induction n generalizing B J k with
  | zero => rfl
  | succ n ih =>
    rw [dim,room,ite_eq_right (by omega),zero_add]
    split
    · apply ih;omega
    · rfl

def debit (B J U a s : ℕ) := batches (dim U a s (J/2+1) B J) J 0

theorem escape {h m B J U Wmax a s : ℕ}
    (hJp : J < p)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (hsup : 3 * h * debit B J U a s <
      ∑ W ∈ Finset.range Wmax, Module.finrank FX (evaluated2 Crt word m B J U W))
    {G : Jet} (pr : Prime G) (gd : G.natDegree = 1) (hJ : jacDet G ≠ 0)
    (ga : a ≤ jetDegree G) (gs : s ≤ seedDegree G) :
    ∃ W < Wmax, ∃ Q ∈ complete2 Crt word m B J U W, substEval2 G (centerEval2 Q) ≠ 0 := by
  by_contra! hall
  have hall_eval : ∀ W < Wmax, ∀ P ∈ evaluated2 Crt word m B J U W,
      substEval2 G P = 0 := by
    intro W hW P hP
    refine Submodule.span_induction (p := fun P _ => substEval2 G P = 0) ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨Q, hQ, rfl⟩; exact hall W hW Q hQ
    · exact map_zero _
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro c x _ hx
      have hsmul : c • x = MvPolynomial.C (MvPolynomial.C c) * x := by
        apply MvPolynomial.ext; intro e; apply MvPolynomial.ext; intro u
        simp [MvPolynomial.coeff_C_mul]
      rw [hsmul, map_mul, hx, mul_zero]
  apply (Nat.not_lt_of_ge _ hsup)
  apply blocks _ _ J Wmax (3*h) _ (dim_empty U a s _ B J _ (by omega))
  intro k hk w hw
  apply total pr gd hJ ga gs U (J/2+1) hJp (by omega) (by omega)
  intro P hP
  constructor
  · intro e m
    obtain ⟨u,hu⟩ : ∃ u, (P.coeff e).coeff u ≠ 0 := by
      by_contra! z
      exact MvPolynomial.mem_support_iff.mp m (by apply MvPolynomial.ext;intro i;simp [z])
    have hfit := evaluated2_le_jet2Filt Crt word hP e u hu
    refine ⟨hfit.1,hfit.2.1,?_⟩
    apply Finset.sup_le
    intro i hi
    exact (evaluated2_le_jet2Filt Crt word hP e i (MvPolynomial.mem_support_iff.mp hi)).2.2.1
  · intro i j ij
    exact hall_eval _ (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left (3*h)
      (by omega : i+j ≤ k)) _) hw) _ (jet2DZ_iter_mem_evaluated2 Crt word i j hP)

end
end Koala6980.Filtration

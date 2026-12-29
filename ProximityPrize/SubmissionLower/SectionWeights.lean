import ProximityPrize.SubmissionLower.SectionChoice
import ProximityPrize.SubmissionLower.Sky021
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
namespace Koala29.Sections
open Finset Atlas71 Atlas71.Multi
open scoped Classical
variable {σ τ ι κ ν : Type} [Fintype τ]
variable {E : (Fin 3 ⊕ ι) ≃ σ} {F : (Fin 3 ⊕ κ) ≃ τ}
variable {e : (τ ⊕ ν) ≃ σ} {j : (κ ⊕ ν) ≃ ι}

private theorem weight_at (e : (τ ⊕ ν) ≃ σ) (r : τ → ℕ) (y : τ) :
    ∑ x, r x * (Finsupp.single (e (.inl x)) 1 : σ →₀ ℕ) (e (.inl y)) = r y := by
  simp [Finsupp.single_apply]

theorem weight_jet (h : Aligned E F e j) (r : τ → ℕ) :
    ∑ x, r x * jetF E (Finsupp.single (e (.inl x)) 1) =
      r (xSlot F 0) + r (xSlot F 1) + r (xSlot F 2) := by
  simp only [jetF, ← h.jet, Nat.mul_add, Finset.sum_add_distrib, weight_at]

theorem weight_idx (h : Aligned E F e j) (r : τ → ℕ) :
    ∑ x, r x * idxF E (Finsupp.single (e (.inl x)) 1) =
      r (xSlot F 1) + 2*r (xSlot F 2) := by
  simp only [idxF, ← h.jet, Nat.mul_add, Finset.sum_add_distrib, weight_at]
  rw [← weight_at e r (xSlot F 2), Finset.mul_sum]
  exact congrArg (r (xSlot F 1) + ·) (sum_congr rfl fun _ _ => Nat.mul_left_comm ..)

theorem weight_seed (h : Aligned E F e j) (r : τ → ℕ) (i : κ) :
    ∑ x, r x * seedF E (j (.inl i)) (Finsupp.single (e (.inl x)) 1) =
      r (seedSlot F i) := by
  simp only [seedF, ← h.seed, weight_at]

theorem weight_param (h : Aligned E F e j) (r : τ → ℕ) (i : ν) :
    ∑ x, r x * seedF E (j (.inr i)) (Finsupp.single (e (.inl x)) 1) = 0 := by
  simp [seedF, ← h.param, Finsupp.single_apply]

end Koala29.Sections
end

import ProximityPrize.SubmissionLower.Shadow
import ProximityPrize.SubmissionLower.Interval

namespace Koala6977.Shadow
open Module Finset
set_option autoImplicit false

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (V : ℕ → Submodule K E) (A B : E →ₗ[K] E)
    [∀ i, FiniteDimensional K (V i)]

theorem curved_of_shadow (hv : Antitone V)
    (ha : ∀ n, ∀ x ∈ V (n+1), A x ∈ V n)
    (hb : ∀ n, ∀ x ∈ V (n+1), B x ∈ V n)
    (comm : ∀ x, A (B x) = B (A x)) {a b : ℕ}
    (detect : ∀ i < b, ∀ x ∈ V (i+1), A x ∈ V (i+1) →
      B x ∈ V (i+1) → x ∈ V (i+2)) :
    Curved (fun n => (finrank K (V n) : ℤ)) a b := by
  intro i hi hi'
  cases i with
  | zero => omega
  | succ j =>
    have eq := shadow_two V A B hv ha hb comm j
      (fun i hi => detect i (by omega))
    have h1 : finrank K (V (j+1)) ≤ finrank K (V j) :=
      Submodule.finrank_mono (hv (Nat.le_succ j))
    have h2 : finrank K (V (j+2)) ≤ finrank K (V (j+1)) :=
      Submodule.finrank_mono (hv (Nat.le_succ (j+1)))
    have h := (Int.ofNat_le.mpr eq)
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_sub h1,
      Int.natCast_sub h2] at h
    push_cast at h ⊢
    rw [add_assoc (j : ℤ) 1 1]
    exact h















end Koala6977.Shadow

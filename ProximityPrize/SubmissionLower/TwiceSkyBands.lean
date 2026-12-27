import ProximityPrize.SubmissionLower.TwiceSkyPackedRows
set_option linter.all false
set_option Elab.async false

namespace Twice

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 32000

namespace Iris71.Certificate

-- Split the evaluation of long tables into independent kernel proofs.
def RowRange (f : ℕ → Bool) (a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → f i = true

theorem RowRange.ofCheck {f : ℕ → Bool} {a b : ℕ}
    (h : allN (b-a) (fun j => f (a+j)) = true) : RowRange f a b := by
  intro i hi hu
  have hh := allN_eq.mp h (i-a) (by omega)
  rwa [Nat.add_sub_of_le hi] at hh

theorem RowRange.join {f : ℕ → Bool} {a b c : ℕ}
    (h : RowRange f a b) (g : RowRange f b c) : RowRange f a c := by
  intro i hi hu
  rcases lt_or_ge i b with hl|hl
  · exact h i hi hl
  exact g i hl hu

theorem Rows.finish (J : Rows) (T₀ TE : ℕ) (f : ℕ → Bool)
    (h : J.z 0 ≤ T₀ ∧ TE < J.z (J.last+1)) (ht : RowRange f 0 (J.last+1)) :
    J.check T₀ TE f = true :=
  by
    rw [Rows.check,Bool.and_eq_true]
    exact ⟨decide_eq_true h,allN_eq.mpr (fun i hi => ht i (Nat.zero_le i) hi)⟩

def MoveRows.linkTest (J : MoveRows) (n S M T₀ d mode s b v denom : ℕ) (C : Rates)
    (R P «X» : ℕ → ℕ) : ℕ → Bool :=
  fun i =>
    C.check S (J.w i) (J.a i) (J.T i) &&
    JointPlan.check n S M T₀ d mode s b v denom (J.z (i+1)) (J.a i) (J.T i)
      (J.u i) (J.c i) (J.D i) (J.plan i) R P «X»

end Iris71.Certificate

end Twice

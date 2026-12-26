import ProximityPrize.SubmissionLower.Arc032
set_option Elab.async true
set_option autoImplicit false
/- AsterSurpluses71 -/
section
/-! Truncated columns and both scalar interpolation surpluses. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

theorem trunc_columns (hd : 0<d) (a w n : ℕ) :
    Contact.columns a w w d n=Contact.columns (min a (n/d)) w w d n := by
  unfold Contact.columns
  symm
  refine sum_subset ?_ ?_
  · intro x hx
    obtain ⟨h₁,h₂⟩ := Contact.entry.mp hx
    exact Contact.entry.mpr ⟨h₁.trans (min_le_left _ _),h₂⟩
  intro x hx he
  obtain ⟨h₁,h₂⟩ := Contact.entry.mp hx
  apply Nat.sub_eq_zero_of_le
  by_contra! h
  apply he
  exact Contact.entry.mpr ⟨le_min h₁ ((Nat.le_div_iff_mul_le hd).mpr (by
    rw [mul_comm];exact h.le)),h₂⟩

def columnsFast (a w d n : ℕ) :=
  let k := min a (n/d)
  n*massFast k w-d*degFast k w

theorem columns_fast (hd : 0<d) (ha : w≤a) (hw : d*w≤n) :
    Contact.columns a w w d n=columnsFast a w d n := by
  have hh := (Nat.le_div_iff_mul_le hd).mpr (show w*d≤n by rw [mul_comm];exact hw)
  rw [trunc_columns hd,linear_fast (le_min ha hh)
    (show d*min a (n/d)≤n from (Nat.mul_le_mul_left d (min_le_right _ _)).trans
      (Nat.mul_div_le n d))]
  rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem sources : Contact.TwoSurpluses := by
  constructor
  · rewrite [primary_cost,linear_fast (by decide) (by decide)]
    decide +kernel
  rewrite [reserve_cost,linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),linear_fast (by decide) (by decide)]
  decide +kernel

end Aster71.Biv
end
end

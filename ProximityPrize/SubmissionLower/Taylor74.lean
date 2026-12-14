import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Shift68
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/Data/Polynomial/TaylorPrefix.lean
open scoped BigOperators

namespace Polynomial

noncomputable section

variable {R : Type*} [CommRing R]

/-- The degree-`< K` polynomial whose first `K` Hasse coefficients at `center` are `c 0`, ...,
`c (K - 1)`.

The finite sum is first formed in the displacement variable and then translated back to the
original variable. -/
def centeredCoefficientPrefix (center : R) (c : ℕ → R) (K : ℕ) : (Polynomial R) :=
  taylor (-center) (∑ i : Fin K, monomial i.val (c i.val))

/-- Translating a centered coefficient prefix to the origin recovers its explicit monomial sum. -/
theorem taylor_centeredCoefficientPrefix (center : R) (c : ℕ → R) (K : ℕ) :
    taylor center (centeredCoefficientPrefix center c K) =
      ∑ i : Fin K, monomial i.val (c i.val) := by
  unfold centeredCoefficientPrefix
  rw [taylor_taylor, add_neg_cancel, taylor_zero]

/-- The translated prefix has exactly the prescribed coefficients below `K` and zero coefficients
at and above `K`. -/
theorem coeff_taylor_centeredCoefficientPrefix (center : R) (c : ℕ → R) (K i : ℕ) :
    (taylor center (centeredCoefficientPrefix center c K)).coeff i =
      if i < K then c i else 0 := by
  classical
  rw [taylor_centeredCoefficientPrefix, finsetSum_coeff]
  by_cases hi : i < K
  · rw [ite_eq_left hi]
    rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin K)]
    · simp
    · intro j _ hj
      rw [coeff_monomial, Finsupp.single_apply, ite_eq_right]
      exact fun h ↦ hj (Fin.ext h)
    · simp
  · rw [ite_eq_right hi]
    apply Finset.sum_eq_zero
    intro j _
    rw [coeff_monomial, Finsupp.single_apply, ite_eq_right]
    intro h
    exact hi (h ▸ j.isLt)
theorem degree_centeredCoefficientPrefix_lt (center : R) (c : ℕ → R) (K : ℕ) :
    (centeredCoefficientPrefix center c K).degree < K := by
  rw [centeredCoefficientPrefix, degree_taylor]
  simpa only [C_mul_X_pow_eq_monomial] using
    degree_sum_fin_lt (fun i : Fin K ↦ c i.val)
end
end Polynomial

import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Taylor74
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
theorem hasseJet_centeredCoefficientPrefix (center : R) (c : ℕ → R) (K : ℕ) :
    hasseJet K center (centeredCoefficientPrefix center c K) = fun i ↦ c i.val := by
  funext i
  rw [hasseJet_eq_taylor_coeff, coeff_taylor_centeredCoefficientPrefix, ite_eq_left i.isLt]

/-- Every shorter Hasse jet of a centered coefficient prefix is the corresponding initial segment
of its prescribed coefficients. -/
theorem hasseJet_centeredCoefficientPrefix_of_le (center : R) (c : ℕ → R) {m K : ℕ}
    (hmK : m ≤ K) :
    hasseJet m center (centeredCoefficientPrefix center c K) = fun i ↦ c i.val := by
  funext i
  rw [hasseJet_eq_taylor_coeff, coeff_taylor_centeredCoefficientPrefix,
    ite_eq_left (i.isLt.trans_le hmK)]

/-- The empty centered coefficient prefix is the zero polynomial. -/
@[simp]
theorem centeredCoefficientPrefix_zero (center : R) (c : ℕ → R) :
    centeredCoefficientPrefix center c 0 = 0 := by
  simp [centeredCoefficientPrefix]

/-- Appending one coefficient adds the corresponding power of `Polynomial.X - center`. -/
theorem centeredCoefficientPrefix_succ (center : R) (c : ℕ → R) (K : ℕ) :
    centeredCoefficientPrefix center c (K + 1) =
      centeredCoefficientPrefix center c K + C (c K) * (Polynomial.X - C center) ^ K := by
  apply taylor_injective center
  rw [map_add, taylor_centeredCoefficientPrefix, taylor_centeredCoefficientPrefix,
    Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  congr 1
  rw [taylor_mul, taylor_C, taylor_pow]
  simp [C_mul_X_pow_eq_monomial]

end

end Polynomial

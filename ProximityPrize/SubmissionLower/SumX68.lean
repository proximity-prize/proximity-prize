import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
namespace MvPolynomial
variable {n R : Type*} [CommRing R]
/-
Copyright (c) 2025 Antoine Chambert-Loir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antoine Chambert-Loir, Johan Commelin, Andrew Yang
-/
-- Adapted from Mathlib/RingTheory/MvPolynomial/IrreducibleQuadratic.lean with the lower benchmark import.
variable (c : n →₀ R)
/-- The linear polynomial $$\sum_i c_i X_i$$. -/
noncomputable def sumSMulX :
    (n →₀ R) →ₗ[R] MvPolynomial n R :=
  Finsupp.linearCombination R MvPolynomial.X

theorem coeff_sumSMulX (i : n) :
    (sumSMulX c).coeff (Finsupp.single i 1) = c i := by
  classical
  rw [sumSMulX, Finsupp.linearCombination_apply, Finsupp.sum, coeff_sum]
  rw [Finset.sum_eq_single i _ (by simp)]
  · simp
  intro j hj hji
  rw [coeff_smul, coeff_X, ite_eq_right]
  · simp
  · rwa [Finsupp.single_left_inj Nat.one_ne_zero]
end MvPolynomial

import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/ToMathlib/MvPolynomial/PolynomialCoefficients.lean
namespace MvPolynomial

noncomputable section

open scoped BigOperators

variable {R σ τ : Type*} [CommSemiring R]

/-! ### The inverse of `optionEquivRight` on generators -/

/-- The inverse of `optionEquivRight` sends the variable `i` to the variable `some i`. -/
@[simp]
theorem optionEquivRight_symm_X (i : σ) :
    (optionEquivRight R σ).symm (MvPolynomial.X i) = MvPolynomial.X (some i) := by
  apply (optionEquivRight R σ).injective
  simp

/-- The inverse of `optionEquivRight` sends a constant `p : R[X]` to `p` evaluated at the variable
`none`. -/
@[simp]
theorem optionEquivRight_symm_C (p : Polynomial R) :
    (optionEquivRight R σ).symm (C p) = Polynomial.aeval (MvPolynomial.X none) p := by
  apply (optionEquivRight R σ).injective
  rw [AlgEquiv.apply_symm_apply, ← Polynomial.aeval_algHom_apply, optionEquivRight_X_none]
  have h := Polynomial.aeval_algHom_apply
    (IsScalarTower.toAlgHom R (Polynomial R) (MvPolynomial σ (Polynomial R))) Polynomial.X p
  simpa [Polynomial.aeval_X_left_apply, algebraMap_eq] using h.symm

private theorem pderiv_aeval_X_none (i : σ) (p : Polynomial R) :
    pderiv (some i) (Polynomial.aeval
      (MvPolynomial.X none : MvPolynomial (Option σ) R) p) = 0 := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]; simp
  | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.aeval_mul,
        Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      rw [pderiv_mul, algebraMap_eq, pderiv_C, pderiv_pow,
        pderiv_X_of_ne (by simp)]
      simp

/-- The inverse of `optionEquivRight` carries a coefficient-variable derivative to the
corresponding derivative in the `some` coordinate. -/
theorem optionEquivRight_symm_pderiv (i : σ)
    (P : MvPolynomial σ (Polynomial R)) :
    (optionEquivRight R σ).symm (pderiv i P) =
      pderiv (some i) ((optionEquivRight R σ).symm P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C p =>
      rw [pderiv_C, map_zero, optionEquivRight_symm_C]
      exact (pderiv_aeval_X_none i p).symm
  | add P Q hP hQ =>
      let φ := (optionEquivRight R σ).symm
      have hp : pderiv i (P + Q) = pderiv i P + pderiv i Q := map_add _ _ _
      have hφ : φ (P + Q) = φ P + φ Q := map_add _ _ _
      have hp' : pderiv (some i) (φ P + φ Q) =
          pderiv (some i) (φ P) + pderiv (some i) (φ Q) := map_add _ _ _
      change φ (pderiv i (P + Q)) = pderiv (some i) (φ (P + Q))
      have hP' : φ (pderiv i P) = pderiv (some i) (φ P) := by
        simpa only [φ] using hP
      have hQ' : φ (pderiv i Q) = pderiv (some i) (φ Q) := by
        simpa only [φ] using hQ
      calc
        φ (pderiv i (P + Q)) = φ (pderiv i P + pderiv i Q) := by rw [hp]
        _ = φ (pderiv i P) + φ (pderiv i Q) := map_add _ _ _
        _ = pderiv (some i) (φ P) + pderiv (some i) (φ Q) := by rw [hP', hQ']
        _ = pderiv (some i) (φ P + φ Q) := hp'.symm
        _ = pderiv (some i) (φ (P + Q)) := by rw [hφ]
  | mul_X P j hP =>
      let φ := (optionEquivRight R σ).symm
      have hvar : φ (pderiv i (MvPolynomial.X j : MvPolynomial σ (Polynomial R))) =
          pderiv (some i) (φ (MvPolynomial.X j)) := by
        by_cases hji : j = i
        · subst j
          simp [φ]
        · simp [φ, hji]
      have hmul : φ (P * MvPolynomial.X j) = φ P * φ (MvPolynomial.X j) := map_mul _ _ _
      change φ (pderiv i (P * MvPolynomial.X j)) = pderiv (some i) (φ (P * MvPolynomial.X j))
      calc
        _ = φ (pderiv i P * MvPolynomial.X j + P * pderiv i (MvPolynomial.X j)) := by
          rw [pderiv_mul]
        _ = φ (pderiv i P) * φ (MvPolynomial.X j) + φ P * φ (pderiv i (MvPolynomial.X j)) := by
          rw [map_add, map_mul, map_mul]
        _ = pderiv (some i) (φ P) * φ (MvPolynomial.X j) +
              φ P * pderiv (some i) (φ (MvPolynomial.X j)) := by rw [hP, hvar]
        _ = pderiv (some i) (φ P * φ (MvPolynomial.X j)) := by rw [pderiv_mul]
        _ = pderiv (some i) (φ (P * MvPolynomial.X j)) := by rw [hmul]
end
end MvPolynomial

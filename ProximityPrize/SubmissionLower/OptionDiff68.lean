import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/ToMathlib/MvPolynomial/RootContraction.lean
namespace MvPolynomial

variable {R σ : Type*} [CommSemiring R]
/-- Under `optionEquivLeft`, the partial derivative in `none` is the univariate derivative. -/
theorem optionEquivLeft_pderiv_none (P : MvPolynomial (Option σ) R) :
    optionEquivLeft R σ (pderiv none P) =
      Polynomial.derivative (optionEquivLeft R σ P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P j hP =>
    cases j with
    | none => simp [Polynomial.derivative_mul, hP, mul_comm]
    | some j => simp [Polynomial.derivative_mul, hP, mul_comm]

end MvPolynomial

import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- From ArkLib/ToMathlib/MvPolynomial/PolynomialCoefficients.lean
namespace MvPolynomial
variable {R : Type*} [CommSemiring R]
theorem aeval_map_optionEquivRight {A σ : Type*} [CommSemiring A] [Algebra R A]
    (x : Option σ → A) (p : MvPolynomial (Option σ) R) :
    aeval (fun j ↦ x (some j))
      (MvPolynomial.map (Polynomial.aeval (x none)).toRingHom
        (optionEquivRight R σ p)) =
        aeval x p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    cases i <;> simp

end MvPolynomial

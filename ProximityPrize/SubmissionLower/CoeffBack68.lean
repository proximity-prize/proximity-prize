import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.CoeffEval68
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- From ArkLib/ToMathlib/MvPolynomial/PolynomialCoefficients.lean
namespace MvPolynomial
variable {R : Type*} [CommSemiring R]
theorem aeval_optionEquivRight_symm {A σ : Type*} [CommSemiring A] [Algebra R A]
    (x : Option σ → A) (p : MvPolynomial σ (Polynomial R)) :
    aeval x ((optionEquivRight R σ).symm p) =
      aeval (fun j ↦ x (some j))
        (MvPolynomial.map (Polynomial.aeval (x none)).toRingHom p) := by
  simpa only [AlgEquiv.apply_symm_apply] using
    (aeval_map_optionEquivRight (R := R) x ((optionEquivRight R σ).symm p)).symm

end MvPolynomial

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

/-- `optionEquivLeft` commutes with maps of polynomial coefficients. -/
theorem map_optionEquivLeft {S : Type*} [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial (Option σ) R) :
    Polynomial.map (map f) (optionEquivLeft R σ P) = optionEquivLeft S σ (map f P) := by
  have he : (Polynomial.mapRingHom (map f)).comp (optionEquivLeft R σ).toRingHom =
      (optionEquivLeft S σ).toRingHom.comp (map f) := by
    ext a : 2
    · simp
    · cases a <;> simp
  exact DFunLike.congr_fun he P
end MvPolynomial

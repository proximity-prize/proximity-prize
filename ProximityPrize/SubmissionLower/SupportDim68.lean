import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Justin Thaler
-/
-- From ArkLib/Data/MvPolynomial/WeightAtMost.lean
namespace MvPolynomial
variable {σ : Type*}
/-- Over a field, the coefficient space of a finite exponent set has dimension its cardinality. -/
theorem finrank_restrictSupport_finset {K : Type*} [Field K] (s : Finset (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K (↑s : Set (σ →₀ ℕ))) = s.card := by
  rw [Module.finrank_eq_card_basis (basisRestrictSupport K (↑s : Set (σ →₀ ℕ)))]
  simp

end MvPolynomial

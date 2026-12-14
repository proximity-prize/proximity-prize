import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Justin Thaler
-/
-- Adapted from ArkLib/Data/MvPolynomial/WeightAtMost.lean
namespace MvPolynomial
variable {σ : Type*} (R : Type*) [CommSemiring R]
/-- The basis vector of `basisRestrictSupport R s` at an exponent `e ∈ s` is the monomial
`monomial e 1`. -/
@[simp]
theorem coe_basisRestrictSupport_apply (s : Set (σ →₀ ℕ)) (e : s) :
    (basisRestrictSupport R s e : MvPolynomial σ R) = monomial e.1 1 := by
  change AddMonoidAlgebra.ofCoeff (R := R) (M := σ →₀ ℕ)
      (↑((Finsupp.supportedEquivFinsupp (M := R) (R := R) s).symm (Finsupp.single e 1))) =
    monomial e.1 1
  rw [Finsupp.supportedEquivFinsupp_symm_single]
  rfl

end MvPolynomial

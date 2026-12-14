import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Residual77
import ProximityPrize.SubmissionLower.Shift75
import ProximityPrize.SubmissionLower.Prefix77
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/Data/Polynomial/Differential/TaylorResidual.lean
namespace PolynomialDifferential

noncomputable section

open MvPolynomial
open scoped BigOperators

section CommSemiring

variable {F : Type*} [CommSemiring F]
theorem optionEquivLeft_universalTaylorJet (K j : ℕ) :
    optionEquivLeft F (Fin K) (universalTaylorJet (F := F) K j) =
      Polynomial.hasseDeriv j (∑ l : Fin K, Polynomial.monomial l.val (MvPolynomial.X l)) := by
  classical
  simp only [universalTaylorJet, map_sum, optionEquivLeft_monomial,
    Polynomial.hasseDeriv_monomial]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hj : j ≤ l.val
  · simp only [hj, ↓reduceIte, Finsupp.add_apply, Finsupp.single_apply,
      Option.some_ne_none, zero_add, Finsupp.some_add,
      Finsupp.some_single_some, Finsupp.some_single_none, add_zero]
    congr 1
    rw [← C_mul_X_eq_monomial, map_natCast]
  · simp [hj, Nat.choose_eq_zero_of_lt (by omega : l.val < j)]
end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Specializing the coefficient variables of the universal residual to `c 0, ..., c (K - 1)`
gives the Taylor expansion at `center` of `Q` specialized at the centered coefficient prefix
`centeredCoefficientPrefix center c K`. -/
theorem map_optionEquivLeft_universalTaylorResidual {r : ℕ} (center : R) (c : ℕ → R) (K : ℕ)
    (Q : DifferentialPolynomial R r) :
    (optionEquivLeft R (Fin K) (universalTaylorResidual K center Q)).map
        (aeval fun i : Fin K ↦ c i.val).toRingHom =
      Polynomial.taylor center
        (differentialSpecialization Q (Polynomial.centeredCoefficientPrefix center c K)) := by
  set φ : MvPolynomial (Option (Fin K)) R →ₐ[R] Polynomial R :=
    (Polynomial.mapAlgHom (aeval fun i : Fin K ↦ c i.val)).comp
      (optionEquivLeft R (Fin K)).toAlgHom with hφ
  set P := Polynomial.centeredCoefficientPrefix center c K
  have hjet (j : ℕ) : φ (universalTaylorJet K j) =
      Polynomial.taylor center (Polynomial.hasseDeriv j P) := by
    rw [hφ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, optionEquivLeft_universalTaylorJet,
      Polynomial.coe_mapAlgHom, ← Polynomial.hasseDeriv_map, ← Polynomial.hasseDeriv_taylor,
      Polynomial.taylor_centeredCoefficientPrefix]
    simp [Polynomial.map_sum, Polynomial.map_monomial]
  have heq : φ.comp (aeval (fun i : Option (Fin (r + 1)) ↦
        i.elim (C center + MvPolynomial.X none) (fun j ↦ universalTaylorJet K j.val))) =
      (Polynomial.taylorAlgHom center).comp (differentialSpecializationHom (d := r) P) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | none =>
      simp [hφ, differentialSpecializationHom, add_comm]
    | some j =>
      simp only [AlgHom.comp_apply, aeval_X, Option.elim_some, hjet]
      simp [differentialSpecializationHom]
  have h := DFunLike.congr_fun heq Q
  rw [AlgHom.comp_apply, AlgHom.comp_apply] at h
  exact h

/-- Coefficientwise form of `map_optionEquivLeft_universalTaylorResidual`: evaluating the
coefficient of `ξ ^ h` at `c 0, ..., c (K - 1)` gives the `h`-th Taylor coefficient at `center` of
`Q` specialized at `centeredCoefficientPrefix center c K`. -/
theorem aeval_universalTaylorResidual_coeff {r : ℕ} (center : R) (c : ℕ → R) (K h : ℕ)
    (Q : DifferentialPolynomial R r) :
    aeval (fun i : Fin K ↦ c i.val)
        ((optionEquivLeft R (Fin K) (universalTaylorResidual K center Q)).coeff h) =
      (Polynomial.taylor center (differentialSpecialization Q
        (Polynomial.centeredCoefficientPrefix center c K))).coeff h := by
  rw [← map_optionEquivLeft_universalTaylorResidual, Polynomial.coeff_map]
  rfl

end CommRing

end

end PolynomialDifferential

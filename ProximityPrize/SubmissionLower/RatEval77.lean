import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Lift77
import ProximityPrize.SubmissionLower.ResEval77
import ProximityPrize.SubmissionLower.Rat77
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/Data/Polynomial/Differential/RationalTaylor.lean
namespace PolynomialDifferential

noncomputable section

open MvPolynomial
open scoped BigOperators
section CommRing

variable {R : Type*} [CommRing R] {r : ℕ}

/-- For any polynomial `P` and `r < l`, the Taylor coefficients `c = (taylor center P).coeff`
satisfy
`R_(l-r)(c₀, ..., c_(l-1)) + (l choose r) c_l S = [X^(l-r)] taylor center (Q(MvPolynomial.X, P, ..., DʳP))`,
where `R_(l-r)` is the coefficient of `ξ ^ (l - r)` in the universal residual and `S` is the
separant at the Hasse jet of `P`. The hypothesis `r < l` is needed for the same reason as in
`coeff_shiftedJetSubstitution_eq_centeredCoefficientPrefix_add`. -/
theorem taylorCoefficient_residual_eq (center : R) (Q : DifferentialPolynomial R r)
    (P : Polynomial R) {l : ℕ} (hl : r < l) :
    aeval (fun i : Fin l ↦ (Polynomial.taylor center P).coeff i.val)
        ((optionEquivLeft R (Fin l) (universalTaylorResidual l center Q)).coeff (l - r)) +
      ((l.choose r : R) * (Polynomial.taylor center P).coeff l) *
        jetEvaluation (separant Q (Fin.last r)) center (polynomialJet center P) =
      (Polynomial.taylor center (differentialSpecialization Q P)).coeff (l - r) := by
  rw [aeval_universalTaylorResidual_coeff, taylor_differentialSpecialization,
    taylor_differentialSpecialization,
    coeff_shiftedJetSubstitution_eq_centeredCoefficientPrefix_add Q center P hl]

/-- Every polynomial solution of `Q(MvPolynomial.X, P, D¹P, ..., DʳP) = 0` satisfies, for each `l > r`, the
affine equation `R_(l-r)(c₀, ..., c_(l-1)) + (l choose r) c_l S = 0` in its Taylor coefficients
`c` at `center`, where `S` is the separant at the Hasse jet of `P`. -/
theorem solution_taylorCoefficient_residual (center : R) (Q : DifferentialPolynomial R r)
    (P : Polynomial R) (hsolution : differentialSpecialization Q P = 0) (l : ℕ) (hl : r < l) :
    aeval (fun i : Fin l ↦ (Polynomial.taylor center P).coeff i.val)
        ((optionEquivLeft R (Fin l) (universalTaylorResidual l center Q)).coeff (l - r)) +
      ((l.choose r : R) * (Polynomial.taylor center P).coeff l) *
        jetEvaluation (separant Q (Fin.last r)) center (polynomialJet center P) = 0 := by
  rw [taylorCoefficient_residual_eq center Q P hl, hsolution, map_zero, Polynomial.coeff_zero]

end CommRing

/-! ### Numerators and rational coefficients -/

variable {F : Type*} [Field F] {r : ℕ}
theorem rationalTaylorCoefficient_initial (center : F) (Q : DifferentialPolynomial F r)
    (jet : Fin (r + 1) → F) (l : Fin (r + 1)) :
    rationalTaylorCoefficient center Q jet l.val = jet l := by
  rw [rationalTaylorCoefficient, rationalTaylorNumerator, dite_eq_left_of_eq_true (eq_true l.isLt)]
  have hl : l.val - r = 0 := by omega
  simp [hl]

/-- For `l > r`, the rational coefficient `c_l` solves the affine equation
`R_(l-r)(c₀, ..., c_(l-1)) + (l choose r) * c_l * S = 0`, where `R_(l-r)` is the coefficient of
`ξ ^ (l - r)` in the universal residual and `S` is the separant at the jet.

Both hypotheses are needed. If `S = 0` the equation has no linear term. If `(l choose r) = 0` in
`F`, which happens for example in characteristic `2` at `r = 1`, `l = 2`, the linear term vanishes
and the rational coefficient is zero, while the constant term need not be. -/
theorem rationalTaylorCoefficient_residual (center : F) (Q : DifferentialPolynomial F r)
    (jet : Fin (r + 1) → F) (l : ℕ) (hl : r < l)
    (hS : aeval jet (initialJetSeparant center Q) ≠ 0)
    (hbin : (l.choose r : F) ≠ 0) :
    aeval (fun i : Fin l ↦ rationalTaylorCoefficient center Q jet i.val)
        ((optionEquivLeft F (Fin l) (universalTaylorResidual l center Q)).coeff (l - r)) +
      ((l.choose r : F) * rationalTaylorCoefficient center Q jet l) *
        aeval jet (initialJetSeparant center Q) = 0 := by
  have hmap := map_clearedSubstitution C (aeval jet).toRingHom
    (initialJetSeparant center Q) hS
    (fun i : Fin l ↦ rationalTaylorNumerator center Q i.val)
    (fun i ↦ 2 * (i.val - r) - 1) (2 * (l - r) - 2)
    ((optionEquivLeft F (Fin l) (universalTaylorResidual l center Q)).coeff (l - r))
    (fun m hm ↦ denominator_weight_le_of_mem_universalTaylorResidual_coeff (by omega : l ≤ r + (l - r)) center Q m hm)
  have hcomp : (aeval jet).toRingHom.comp C = RingHom.id F := by
    ext x
    simp
  rw [hcomp] at hmap
  change (aeval jet) _ = (aeval jet) _ ^ _ * aeval
    (fun i : Fin l ↦ rationalTaylorCoefficient center Q jet i.val) _ at hmap
  have hn : ¬l < r + 1 := by omega
  conv_lhs =>
    arg 2
    arg 1
    arg 2
    rw [rationalTaylorCoefficient, rationalTaylorNumerator, dite_eq_right_of_eq_false (eq_false hn)]
  simp only [map_mul, map_neg, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hmap]
  have he : 2 * (l - r) - 1 = (2 * (l - r) - 2) + 1 := by omega
  rw [he, pow_succ]
  field_simp
  ring

/-- The affine equation of `rationalTaylorCoefficient_residual`, with the residual term written as
the Taylor coefficient of order `l - r` at `center` of `Q` specialized at the centered prefix of
the first `l` rational coefficients. -/
theorem rationalTaylorCoefficient_residual_prefix (center : F) (Q : DifferentialPolynomial F r)
    (jet : Fin (r + 1) → F) (l : ℕ) (hl : r < l)
    (hS : jetEvaluation (separant Q (Fin.last r)) center jet ≠ 0)
    (hbin : (l.choose r : F) ≠ 0) :
    (Polynomial.taylor center (differentialSpecialization Q
        (Polynomial.centeredCoefficientPrefix center
          (rationalTaylorCoefficient center Q jet) l))).coeff (l - r) +
      ((l.choose r : F) * rationalTaylorCoefficient center Q jet l) *
        jetEvaluation (separant Q (Fin.last r)) center jet = 0 := by
  rw [← aeval_initialJetSeparant] at hS ⊢
  rw [← aeval_universalTaylorResidual_coeff]
  exact rationalTaylorCoefficient_residual center Q jet l hl hS hbin

/-- Uniqueness of the rational parametrization. Let `c : ℕ → F` start with the initial jet and,
for every `r < l ≤ L`, solve the affine equation of `rationalTaylorCoefficient_residual`. If the
separant at the jet and the binomial pivots `(l choose r)` for `r < l ≤ L` are nonzero, then
`c l` is the rational coefficient for every `l ≤ L`. -/
theorem eq_rationalTaylorCoefficient_of_residual (center : F) (Q : DifferentialPolynomial F r)
    (jet : Fin (r + 1) → F) (c : ℕ → F) (L : ℕ)
    (hinit : ∀ i : Fin (r + 1), c i.val = jet i)
    (hS : aeval jet (initialJetSeparant center Q) ≠ 0)
    (hbin : ∀ l, r < l → l ≤ L → (l.choose r : F) ≠ 0)
    (hc : ∀ l, r < l → l ≤ L →
      aeval (fun i : Fin l ↦ c i.val)
          ((optionEquivLeft F (Fin l) (universalTaylorResidual l center Q)).coeff (l - r)) +
        ((l.choose r : F) * c l) * aeval jet (initialJetSeparant center Q) = 0)
    (l : ℕ) (hlL : l ≤ L) :
    c l = rationalTaylorCoefficient center Q jet l := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    by_cases hl : l < r + 1
    · rw [hinit ⟨l, hl⟩, rationalTaylorCoefficient_initial center Q jet ⟨l, hl⟩]
    · have hlr : r < l := by omega
      have hrat := rationalTaylorCoefficient_residual center Q jet l hlr hS (hbin l hlr hlL)
      have hprior : (fun i : Fin l ↦ rationalTaylorCoefficient center Q jet i.val) =
          fun i ↦ c i.val := by
        funext i
        exact (ih i.val i.isLt (i.isLt.le.trans hlL)).symm
      rw [hprior] at hrat
      have hdiff : ((l.choose r : F) * (c l - rationalTaylorCoefficient center Q jet l)) *
          aeval jet (initialJetSeparant center Q) = 0 := by
        linear_combination hc l hlr hlL - hrat
      have hleft := (mul_eq_zero.mp hdiff).resolve_right hS
      exact sub_eq_zero.mp ((mul_eq_zero.mp hleft).resolve_left (hbin l hlr hlL))

/-- A polynomial solution of `Q(MvPolynomial.X, P, D¹P, ..., DʳP) = 0` has the rational Taylor coefficients:
if the separant at the Hasse jet of `P` is nonzero and `(i choose r) ≠ 0` for `r < i ≤ l`, then
`rationalTaylorCoefficient center Q (polynomialJet center P) l` is the Taylor coefficient of `P`
of order `l` at `center`. Both hypotheses are needed, as explained at
`rationalTaylorCoefficient_residual`. -/
theorem rationalTaylorCoefficient_eq_solution (center : F) (Q : DifferentialPolynomial F r)
    (P : Polynomial F) (hsolution : differentialSpecialization Q P = 0)
    (hseparant : jetEvaluation (separant Q (Fin.last r)) center (polynomialJet center P) ≠ 0)
    (l : ℕ) (hbin : ∀ i, r < i → i ≤ l → (i.choose r : F) ≠ 0) :
    rationalTaylorCoefficient center Q (polynomialJet center P) l =
      (Polynomial.taylor center P).coeff l := by
  refine (eq_rationalTaylorCoefficient_of_residual center Q (polynomialJet center P)
    (Polynomial.taylor center P).coeff l
    (fun i ↦ (Polynomial.hasseJet_eq_taylor_coeff _ _ _ i).symm)
    (by rwa [aeval_initialJetSeparant]) hbin (fun i hi _ ↦ ?_) l le_rfl).symm
  rw [aeval_initialJetSeparant]
  exact solution_taylorCoefficient_residual center Q P hsolution i hi

end

end PolynomialDifferential

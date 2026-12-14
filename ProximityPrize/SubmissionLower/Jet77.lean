import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Jet75
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Kai Zhe Zheng
-/
-- Adapted from ArkLib/Data/Polynomial/Differential/JetDegree.lean
namespace PolynomialDifferential

noncomputable section

open Polynomial

variable {F : Type*} {d D : ℕ}
theorem separant_total_le [CommSemiring F] (Q : DifferentialPolynomial F d)
    (j : Fin (d + 1)) :
    jetTotalDegree (separant Q j) ≤ jetTotalDegree Q - 1 :=
  MvPolynomial.weightedTotalDegree_pderiv_le_sub jetDegreeWeight (some j) Q

section CommSemiring

variable {R : Type*} [CommSemiring R] {r : ℕ}

open MvPolynomial
theorem totalDegree_initialJetEquation_le (center : R) (Q : DifferentialPolynomial R r) :
    (initialJetEquation center Q).totalDegree ≤ jetTotalDegree Q := by
  rw [← weightedTotalDegree_one]
  apply weightedTotalDegree_aeval_le_of_le
  intro i
  cases i with
  | none => simp
  | some j =>
    simp only [Option.elim_some, weightedTotalDegree_one]
    exact (totalDegree_monomial_le _ _).trans (by simp)

/-- Setting the independent variable to a constant does not increase the degree in the highest jet
coordinate. -/
theorem degreeOf_initialJetEquation_le (center : R)
    (Q : DifferentialPolynomial R r) :
    (initialJetEquation center Q).degreeOf (Fin.last r) ≤ Q.degreeOf (some (Fin.last r)) := by
  cases subsingleton_or_nontrivial R
  · rw [Subsingleton.elim (initialJetEquation center Q) 0, MvPolynomial.degreeOf_zero]
    exact Nat.zero_le _
  rw [← weightedTotalDegree_piSingle, ← weightedTotalDegree_piSingle (some (Fin.last r))]
  apply weightedTotalDegree_aeval_le_of_le
  intro i
  cases i with
  | none => simp
  | some j =>
    by_cases hj : j = Fin.last r
    · subst j
      simp [weightedTotalDegree_piSingle]
    · simp [weightedTotalDegree_piSingle, degreeOf_X, Ne.symm hj]

/-- Taking a partial derivative of the initial equation in `Y_j` gives the initial equation of
the separant in `Y_j`. -/
theorem pderiv_initialJetEquation (center : R) (Q : DifferentialPolynomial R r)
    (j : Fin (r + 1)) :
    pderiv j (initialJetEquation center Q) = initialJetEquation center (separant Q j) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C c => simp [initialJetEquation, separant]
  | add P Q hP hQ => simpa [initialJetEquation, separant] using congrArg₂ (· + ·) hP hQ
  | mul_X P i hP =>
    simp only [initialJetEquation, separant] at hP
    cases i with
    | none =>
      simp only [aeval_eq_bind₁] at hP
      simp [initialJetEquation, separant, hP]
    | some i =>
      simp only [initialJetEquation, separant, map_mul, MvPolynomial.aeval_X,
        pderiv_mul, pderiv_X, map_add]
      rw [hP]
      by_cases hi : i = j
      · subst i
        simp
      · simp [hi]

end CommSemiring

end

end PolynomialDifferential

import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.RatEval77
import ProximityPrize.SubmissionLower.Chart77
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/Data/Polynomial/Differential/TaylorChart.lean
namespace PolynomialDifferential

noncomputable section

open MvPolynomial
open scoped BigOperators
variable {F : Type*} [Field F] {r : ℕ}
theorem polynomialJet_rationalTaylorPolynomial (center : F) (Q : DifferentialPolynomial F r)
    {K : ℕ} (hK : r < K) (jet : Fin (r + 1) → F) :
    polynomialJet (d := r) center (rationalTaylorPolynomial center Q K jet) = jet := by
  rw [rationalTaylorPolynomial, polynomialJet_eq_hasse77,
    Polynomial.hasseJet_centeredCoefficientPrefix_of_le center _ (by omega : r + 1 ≤ K)]
  funext j
  exact rationalTaylorCoefficient_initial center Q jet j
theorem rationalTaylorPolynomial_polynomialJet (center : F) (Q : DifferentialPolynomial F r)
    (P : Polynomial F) (hsolution : differentialSpecialization Q P = 0)
    (hseparant : jetEvaluation (separant Q (Fin.last r)) center (polynomialJet center P) ≠ 0)
    {K : ℕ} (hP : P.degree < K) (hbin : ∀ i, r < i → i < K → (i.choose r : F) ≠ 0) :
    rationalTaylorPolynomial center Q K (polynomialJet center P) = P := by
  apply Polynomial.taylor_injective center
  ext i
  rw [rationalTaylorPolynomial, Polynomial.coeff_taylor_centeredCoefficientPrefix]
  split_ifs with hi
  · exact rationalTaylorCoefficient_eq_solution center Q P hsolution hseparant i
      (fun j hj hji ↦ hbin j hj (hji.trans_lt hi))
  · refine (Polynomial.coeff_eq_zero_of_degree_lt ?_).symm
    rw [Polynomial.degree_taylor]
    exact hP.trans_le (by exact_mod_cast not_lt.mp hi)
end
end PolynomialDifferential

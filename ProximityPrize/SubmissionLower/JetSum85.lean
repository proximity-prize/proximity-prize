import ProximityPrize.SubmissionLower.JetIter85
import ProximityPrize.SubmissionLower.SourceCol68
import ProximityPrize.SubmissionLower.JetTotal68
-- Adapted from ArkLib.Data.Polynomial.Differential.{DerivativeDescent,RecursiveCount}
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
namespace PolynomialDifferential

noncomputable section

variable {F : Type*} {d : ℕ} [CommSemiring F]
def JetDegreeCastsNeZero (Q : DifferentialPolynomial F d) (s : Fin (d + 1)) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ jetDegree Q s → (k : F) ≠ 0

/-- The usual characteristic guard implies `JetDegreeCastsNeZero`. The disjunct
`ringChar F = 0` covers characteristic zero. -/
theorem jetDegreeCastsNeZero_of_ringChar {Q : DifferentialPolynomial F d} {s : Fin (d + 1)}
    (h : ringChar F = 0 ∨ jetDegree Q s < ringChar F) : JetDegreeCastsNeZero Q s :=
  fun _ hk hkt ↦ natCast_ne_zero_of_ringChar_eq_zero_or_lt h hk hkt

theorem jetDegree_separant_le_sub_one (Q : DifferentialPolynomial F d) (s : Fin (d + 1)) :
    jetDegree (separant Q s) s ≤ jetDegree Q s - 1 :=
  MvPolynomial.degreeOf_pderiv_le_sub_one (some s) Q

theorem separant_ne_zero [NoZeroDivisors F] (Q : DifferentialPolynomial F d) (s : Fin (d + 1))
    (hcast : (jetDegree Q s : F) ≠ 0) : separant Q s ≠ 0 :=
  MvPolynomial.pderiv_ne_zero_of_natCast_ne_zero (some s) Q hcast

/-- The total jet degree is at most the sum of the individual jet degrees. The inequality can be
strict: `Y₀ + Y₁` has total jet degree `1` and individual degrees `1` and `1`. -/
theorem jetTotalDegree_le_sum_jetDegree (Q : DifferentialPolynomial F d) :
    jetTotalDegree Q ≤ ∑ j : Fin (d + 1), jetDegree Q j := by
  refine (jetTotalDegree_le_iff Q _).mpr fun u hu ↦ ?_
  rw [totalJetDegree_eq_sum]
  exact Finset.sum_le_sum fun j _ ↦ MvPolynomial.monomial_le_degreeOf (some j) hu

/-- If every individual jet degree is at most `t`, the total jet degree is at most `(d + 1) * t`.
-/
theorem jetTotalDegree_le_mul (Q : DifferentialPolynomial F d) {t : ℕ}
    (hdegree : ∀ j, jetDegree Q j ≤ t) : jetTotalDegree Q ≤ (d + 1) * t :=
  (jetTotalDegree_le_sum_jetDegree Q).trans <| by
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hdegree j

end
end PolynomialDifferential

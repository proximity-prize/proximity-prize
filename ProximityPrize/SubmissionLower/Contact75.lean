import ProximityPrize.SubmissionLower.Identity75
import ProximityPrize.SubmissionLower.Sat75
import ProximityPrize.SubmissionLower.TaylorLift74
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/Local/Contact.lean for the lower benchmark.

open PolynomialDifferential

noncomputable section

namespace ReedSolomon.HiddenDerivative

open MvPolynomial

variable {R : Type*} [CommRing R] {d m : ℕ}

/-- Let `F` be a local polynomial whose monomials of contact order below `m` all have coefficient
zero. Evaluating `F` at `T ↦ X`, `E ↦ error` and `Y_(j+1) ↦ (D^(j+1)P)(center + X)` gives a
multiple of `X ^ m` whenever `X ^ d ∣ error`. The divisibility of `error` is needed because `E`
has contact weight `d`. -/
theorem X_pow_dvd_localPolynomialEvaluation_of_lowContact (F : LocalPolynomial R d)
    (hcoeff : ∀ e, localContactOrder d e < m → F.coeff e = 0)
    (center : R) (P error : Polynomial R) (herror : Polynomial.X ^ d ∣ error) :
    Polynomial.X ^ m ∣ localPolynomialEvaluation center P error F := by
  have hF : F ∈ restrictWeightedOrder (R := R) (localContactWeight d) m :=
    mem_restrictWeightedOrder.mpr fun e he ↦
      not_lt.mp fun h ↦ mem_support_iff.mp he (hcoeff e h)
  have hg (v : LocalVariable d) :
      Polynomial.X ^ localContactWeight d v ∣ localPolynomialValues center P error v := by
    rcases v with _ | _ | j
    · simp [localContactWeight, localPolynomialValues]
    · exact herror
    · simp [localContactWeight]
  exact pow_dvd_eval₂Hom_of_mem_restrictWeightedOrder Polynomial.C hF hg

/-- If `Q` satisfies the local constraints of order `m` at `(center, received)` and
`P(center) = received`, then `X ^ m` divides the shifted-jet substitution
`Q(center + X, P(center + X), ..., (DᵈP)(center + X))`. The hypothesis `P(center) = received`
is needed: the constraints only see `P` through the received value at `center`. -/
theorem X_pow_dvd_shiftedJetSubstitution_of_contact (Q : DifferentialPolynomial R d)
    (P : Polynomial R) (center received : R) (hP : P.eval center = received)
    (hQ : SatisfiesLocalConstraints m center received Q) :
    Polynomial.X ^ m ∣ shiftedJetSubstitution center P Q := by
  rw [← localPolynomialEvaluation_unscaled_backwardError Q center received P hP]
  exact X_pow_dvd_localPolynomialEvaluation_of_lowContact _
    ((satisfiesLocalConstraints_iff_coeff_eq_zero m center received Q).mp hQ) center P _
    (Polynomial.X_pow_dvd_normalizedBackwardTaylorError center P d)

/-- Centered form of `X_pow_dvd_shiftedJetSubstitution_of_contact`: the local constraints of order
`m` at `(center, P(center))` force `(X - center) ^ m ∣ Q(X, P, D¹P, ..., DᵈP)`. -/
theorem X_sub_C_pow_dvd_differentialSpecialization_of_contact (Q : DifferentialPolynomial R d)
    (P : Polynomial R) (center received : R) (hP : P.eval center = received)
    (hQ : SatisfiesLocalConstraints m center received Q) :
    (Polynomial.X - Polynomial.C center) ^ m ∣ differentialSpecialization Q P := by
  rw [← Polynomial.X_pow_dvd_taylor_iff_X_sub_C_pow_dvd, taylor_differentialSpecialization]
  exact X_pow_dvd_shiftedJetSubstitution_of_contact Q P center received hP hQ

end ReedSolomon.HiddenDerivative

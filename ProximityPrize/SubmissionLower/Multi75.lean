import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Contact75
import ProximityPrize.SubmissionLower.Deg75
import ProximityPrize.SubmissionLower.Roots75
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/Global/Multiplicity.lean
open PolynomialDifferential Polynomial

namespace ReedSolomon.HiddenDerivative

variable {ι R : Type*} [CommRing R] [IsDomain R] {D A d m M W : ℕ}
theorem differentialSpecialization_eq_zero_of_differentialWeightedDegree_lt
    (points received : ι → R) (indices : Finset ι) {Q : DifferentialPolynomial R d}
    (hdegree : differentialWeightedDegree D Q < m * A)
    (hconstraints : ∀ i ∈ indices, SatisfiesLocalConstraints m (points i) (received i) Q)
    (P : (Polynomial R)) (hPdegree : P.natDegree ≤ D) (hpoints : Set.InjOn points (indices : Set ι))
    (hcard : A ≤ indices.card) (hagreements : ∀ i ∈ indices, P.eval (points i) = received i) :
    differentialSpecialization Q P = 0 :=
  eq_zero_of_natDegree_lt_mul_of_pow_X_sub_C_dvd_at_injOn points indices m A hpoints hcard
    (fun i hi ↦ X_sub_C_pow_dvd_differentialSpecialization_of_contact Q P (points i) (received i)
      (hagreements i hi) (hconstraints i hi))
    ((natDegree_differentialSpecialization_le Q P hPdegree).trans_lt hdegree)

end ReedSolomon.HiddenDerivative

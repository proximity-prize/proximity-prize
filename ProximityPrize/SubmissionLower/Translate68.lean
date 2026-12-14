import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.HTrans68
import ProximityPrize.SubmissionLower.WeightedWeight68
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/Local/Translation.lean
open PolynomialDifferential

noncomputable section

namespace ReedSolomon.HiddenDerivative

open MvPolynomial

variable {R : Type*} [CommRing R] {d m : ℕ}
theorem globalPointTranslation_mem_restrictWeightAtMost {M : Type*} [AddCommMonoid M]
    [PartialOrder M] [IsOrderedAddMonoid M] {w : JetVariable d → M} (hX : 0 ≤ w none)
    (hY₀ : 0 ≤ w (some 0)) (center received : R) {a : M} {Q : DifferentialPolynomial R d}
    (hQ : Q ∈ restrictWeightAtMost (R := R) w a) :
    globalPointTranslation center received Q ∈ restrictWeightAtMost (R := R) w a := by
  refine bind₁_mem_restrictWeightAtMost (fun v => ?_) hQ
  rcases v with _ | j
  · exact add_mem (C_mem_restrictWeightAtMost w hX _) (X_mem_restrictWeightAtMost w _ le_rfl)
  · refine Fin.cases ?_ (fun i => ?_) j
    · exact add_mem (C_mem_restrictWeightAtMost w hY₀ _) (X_mem_restrictWeightAtMost w _ le_rfl)
    · simpa [globalPointTranslationImage] using
        X_mem_restrictWeightAtMost (R := R) w (some i.succ) le_rfl

end ReedSolomon.HiddenDerivative

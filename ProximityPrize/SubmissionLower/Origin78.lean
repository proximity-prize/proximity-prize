import ProximityPrize.SubmissionLower.HTrans68
import ProximityPrize.SubmissionLower.Constraint68
import ProximityPrize.Benchmark.TargetLower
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
/-- The local constraint map at `(center, received)` applied to a translate by
`(center', received')` is the constraint map at `(center' + center, received' + received)`. -/
theorem localConstraintAt_globalPointTranslation (center received center' received' : R)
    (Q : DifferentialPolynomial R d) :
    localConstraintAt m center received (globalPointTranslation center' received' Q) =
      localConstraintAt m (center' + center) (received' + received) Q := by
  simp only [localConstraintAt, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [← AlgHom.comp_apply, unscaledLocalSubstitution_comp_globalPointTranslation]

/-- The local constraint map at `(center, received)` is the constraint map at `(0, 0)` after
translation by `(center, received)`. -/
theorem localConstraintAt_eq_zero_globalPointTranslation (center received : R)
    (Q : DifferentialPolynomial R d) :
    localConstraintAt m center received Q =
      localConstraintAt m 0 0 (globalPointTranslation center received Q) := by
  rw [localConstraintAt_globalPointTranslation, add_zero, add_zero]

end ReedSolomon.HiddenDerivative

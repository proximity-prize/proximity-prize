import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.HCoords68
import ProximityPrize.SubmissionLower.SourceCol68
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/Symbolic/ConstraintMatrix.lean
open PolynomialDifferential
open scoped Polynomial Matrix

noncomputable section

namespace ReedSolomon.HiddenDerivative

open MvPolynomial

variable {R : Type*} [CommRing R] {d : ℕ} {ι κ : Type*}

/-! ### The matrix and its kernel -/

/-- The local constraint matrix: the entry in row `(i, e)` and column `j` is the coefficient of
the low-contact exponent `e` in the unscaled substitution of `(columns j).polynomial` at
`(centers i, received i)`. -/
def localConstraintMatrix (m : ℕ) (centers received : ι → R)
    (columns : κ → SourceColumn d) :
    Matrix (ι × LowContactIndex d m) κ R := fun row j =>
  localConstraintCoordinatesAt m (centers row.1) (received row.1) (columns j).polynomial row.2

end ReedSolomon.HiddenDerivative

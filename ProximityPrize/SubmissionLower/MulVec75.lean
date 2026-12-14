import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Kernel75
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
variable [Fintype κ]

/-- Row `(i, e)` of `M *ᵥ v` is the coordinate at `e` of the local constraints of the interpolant
at point `i`. -/
theorem localConstraintMatrix_mulVec_apply (m : ℕ) (centers received : ι → R)
    (columns : κ → SourceColumn d) (v : κ → R) (row : ι × LowContactIndex d m) :
    (localConstraintMatrix m centers received columns *ᵥ v) row =
      localConstraintCoordinatesAt m (centers row.1) (received row.1)
        (SourceColumn.interpolant columns v) row.2 := by
  simp only [Matrix.mulVec, dotProduct, SourceColumn.interpolant_eq_sum_smul, map_sum,
    map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- A coefficient vector is in the kernel of the local constraint matrix exactly when its
interpolant satisfies the local constraints at every point. -/
theorem localConstraintMatrix_mulVec_eq_zero_iff (m : ℕ) (centers received : ι → R)
    (columns : κ → SourceColumn d) (v : κ → R) :
    localConstraintMatrix m centers received columns *ᵥ v = 0 ↔
      ∀ i, SatisfiesLocalConstraints m (centers i) (received i)
        (SourceColumn.interpolant columns v) := by
  simp only [satisfiesLocalConstraints_iff_coordinates_eq_zero, funext_iff, Pi.zero_apply,
    localConstraintMatrix_mulVec_apply, Prod.forall]
variable [Fintype ι]
theorem localConstraintMatrix_ne_zero_mem_range (m : ℕ) (centers received : ι → R)
    (columns : κ → SourceColumn d) (row : ι × LowContactIndex d m) (j : κ)
    (h : localConstraintMatrix m centers received columns row j ≠ 0) :
    row ∈ Set.range
      (Subtype.val : localConstraintSupportedRows m centers received columns → _) :=
  ⟨⟨row, (mem_localConstraintSupportedRows_iff m centers received columns row).mpr
      ⟨j, h⟩⟩, rfl⟩

end ReedSolomon.HiddenDerivative

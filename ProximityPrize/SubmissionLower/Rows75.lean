import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.LocalMatrix68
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
@[simp]
theorem localConstraintMatrix_apply (m : ℕ) (centers received : ι → R)
    (columns : κ → SourceColumn d) (row : ι × LowContactIndex d m) (j : κ) :
    localConstraintMatrix m centers received columns row j =
      (unscaledLocalSubstitution d (centers row.1) (received row.1)
        (columns j).polynomial).coeff row.2.1 :=
  rfl
variable [Fintype κ]
variable [Fintype ι]

/-- The rows `(i, e)` of the local constraint matrix with a nonzero entry: `e` lies in the support
of the substitution of some column at point `i`. -/
def localConstraintSupportedRows (m : ℕ) (centers received : ι → R)
    (columns : κ → SourceColumn d) : Finset (ι × LowContactIndex d m) := by
  classical
  exact Finset.univ.biUnion fun i => Finset.univ.biUnion fun j =>
    ((unscaledLocalSubstitution d (centers i) (received i) (columns j).polynomial).support.subtype
      fun e => localContactOrder d e < m).image (Prod.mk i)

/-- A row is supported exactly when it has a nonzero entry. -/
theorem mem_localConstraintSupportedRows_iff (m : ℕ) (centers received : ι → R)
    (columns : κ → SourceColumn d) (row : ι × LowContactIndex d m) :
    row ∈ localConstraintSupportedRows m centers received columns ↔
      ∃ j, localConstraintMatrix m centers received columns row j ≠ 0 := by
  classical
  obtain ⟨i, e⟩ := row
  simp only [localConstraintSupportedRows, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_subtype, mem_support_iff, Prod.mk.injEq,
    localConstraintMatrix_apply]
  constructor
  · rintro ⟨i', j, e', he', rfl, rfl⟩
    exact ⟨j, he'⟩
  · rintro ⟨j, hj⟩
    exact ⟨i, j, e, hj, rfl, rfl⟩

end ReedSolomon.HiddenDerivative

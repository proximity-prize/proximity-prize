import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.HSub68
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

/-- Generator images of `globalPointTranslation`: `MvPolynomial.X ↦ center + MvPolynomial.X`, `Y₀ ↦ received + Y₀`, and
`Y_(j+1) ↦ Y_(j+1)`. -/
def globalPointTranslationImage (d : ℕ) (center received : R) :
    JetVariable d → DifferentialPolynomial R d
  | none => C center + MvPolynomial.X none
  | some j => Fin.cases (C received + MvPolynomial.X (some 0)) (fun i => MvPolynomial.X (some i.succ)) j

/-- Translate the point coordinates `MvPolynomial.X` and `Y₀` of a differential polynomial by
`(center, received)`. -/
def globalPointTranslation (center received : R) :
    DifferentialPolynomial R d →ₐ[R] DifferentialPolynomial R d :=
  bind₁ (globalPointTranslationImage d center received)

/-- `globalPointTranslation center received` sends `MvPolynomial.X` to `center + MvPolynomial.X`. -/
@[simp]
theorem globalPointTranslation_X (center received : R) :
    globalPointTranslation (d := d) center received (MvPolynomial.X none) = C center + MvPolynomial.X none := by
  simp [globalPointTranslation, globalPointTranslationImage]

/-- `globalPointTranslation center received` sends `Y₀` to `received + Y₀`. -/
@[simp]
theorem globalPointTranslation_Y_zero (center received : R) :
    globalPointTranslation (d := d) center received (MvPolynomial.X (some 0)) = C received + MvPolynomial.X (some 0) := by
  simp [globalPointTranslation, globalPointTranslationImage]

/-- `globalPointTranslation center received` fixes `Y_(j+1)`. -/
@[simp]
theorem globalPointTranslation_Y_succ (center received : R) (j : Fin d) :
    globalPointTranslation (d := d) center received (MvPolynomial.X (some j.succ)) = MvPolynomial.X (some j.succ) := by
  simp [globalPointTranslation, globalPointTranslationImage]
/-- The unscaled local substitution at `(center, received)` after translation by
`(center', received')` is the unscaled substitution at `(center' + center, received' + received)`.
-/
theorem unscaledLocalSubstitution_comp_globalPointTranslation
    (center received center' received' : R) :
    (unscaledLocalSubstitution d center received).comp
        (globalPointTranslation center' received') =
      unscaledLocalSubstitution d (center' + center) (received' + received) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rcases v with _ | j
  · simp only [AlgHom.coe_comp, Function.comp_apply, globalPointTranslation_X, map_add,
      algHom_C, algebraMap_eq, unscaledLocalSubstitution_X]
    ring
  · refine Fin.cases ?_ (fun i => ?_) j
    · simp only [AlgHom.coe_comp, Function.comp_apply, globalPointTranslation_Y_zero, map_add,
        algHom_C, algebraMap_eq, unscaledLocalSubstitution_Y_zero]
      ring
    · simp


end ReedSolomon.HiddenDerivative

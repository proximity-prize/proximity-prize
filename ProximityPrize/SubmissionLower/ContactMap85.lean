import ProximityPrize.SubmissionLower.Kernel75
import ProximityPrize.SubmissionLower.ContactCoeff68
-- Adapted from ArkLib.Data.CodingTheory.HiddenDerivative.Interpolation.Local.ConstraintMap
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Zhe Zheng, Quang Dao, Justin Thaler
-/
open PolynomialDifferential
namespace ReedSolomon.HiddenDerivative

open MvPolynomial

variable {R : Type*} [CommRing R]
variable {d D A M W : ℕ}
theorem map_projectLowContact {S : Type*} [CommRing S] (φ : R →+* S) (m : ℕ)
    (P : LocalPolynomial R d) :
    MvPolynomial.map φ (projectLowContact m P) =
      projectLowContact m (MvPolynomial.map φ P) := by
  ext e
  rw [coeff_map, coeff_projectLowContact, coeff_projectLowContact]
  rw [coeff_map]
  by_cases he : localContactOrder d e < m <;> simp [he]

theorem SatisfiesLocalConstraints.map {S : Type*} [CommRing S] (φ : R →+* S) (m : ℕ)
    (center received : R) (Q : DifferentialPolynomial R d)
    (hQ : SatisfiesLocalConstraints m center received Q) :
    SatisfiesLocalConstraints m (φ center) (φ received) (MvPolynomial.map φ Q) := by
  rw [SatisfiesLocalConstraints, localConstraintAt, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply] at hQ ⊢
  rw [← map_unscaledLocalSubstitution, ← map_projectLowContact]
  simpa using congrArg (MvPolynomial.map φ) hQ

end ReedSolomon.HiddenDerivative

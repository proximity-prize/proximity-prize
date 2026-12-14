import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Rows75
import ProximityPrize.SubmissionLower.Sat75
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Zhe Zheng, Quang Dao, Justin Thaler
-/
-- Adapted from ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/Local/ConstraintMap.lean
open PolynomialDifferential

noncomputable section

namespace ReedSolomon.HiddenDerivative

open MvPolynomial

variable {R : Type*} [CommRing R]
variable {d D A M W : ℕ}
theorem lowContactCoefficients_eq_zero_iff (m : ℕ) (F : LocalPolynomial R d) :
    lowContactCoefficients (R := R) m F = 0 ↔
      ∀ e, localContactOrder d e < m → F.coeff e = 0 := by
  constructor
  · intro h e he
    simpa [lowContactCoefficients] using congrFun h ⟨e, he⟩
  · intro h
    ext e
    simpa [lowContactCoefficients] using h e.1 e.2

/-- The polynomial and coordinate forms of the low-contact projection have the same kernel. -/
theorem projectLowContact_eq_zero_iff_lowContactCoefficients_eq_zero
    (m : ℕ) (F : LocalPolynomial R d) :
    projectLowContact (R := R) m F = 0 ↔ lowContactCoefficients (R := R) m F = 0 := by
  rw [projectLowContact_eq_zero_iff, lowContactCoefficients_eq_zero_iff]
theorem map_unscaledLocalSubstitution {S : Type*} [CommRing S] (φ : R →+* S)
    (center received : R) (Q : DifferentialPolynomial R d) :
    MvPolynomial.map φ (unscaledLocalSubstitution d center received Q) =
      unscaledLocalSubstitution d (φ center) (φ received) (MvPolynomial.map φ Q) := by
  have hhom : (MvPolynomial.map φ).comp
      (unscaledLocalSubstitution d center received).toRingHom =
      (unscaledLocalSubstitution d (φ center) (φ received)).toRingHom.comp
        (MvPolynomial.map φ) := by
    refine MvPolynomial.ringHom_ext (fun a => by simp) fun v => ?_
    rcases v with _ | j
    · simp
    · refine Fin.cases ?_ (fun i => ?_) j
      · simp [localCorrection]
      · simp
  exact RingHom.congr_fun hhom Q
theorem satisfiesLocalConstraints_iff_coordinates_eq_zero
    (m : ℕ) (center received : R) (Q : DifferentialPolynomial R d) :
    SatisfiesLocalConstraints m center received Q ↔
      localConstraintCoordinatesAt m center received Q = 0 :=
  projectLowContact_eq_zero_iff_lowContactCoefficients_eq_zero m _

end ReedSolomon.HiddenDerivative

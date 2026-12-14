import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Constraint68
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
theorem projectLowContact_eq_zero_iff (m : ℕ) (F : LocalPolynomial R d) :
    projectLowContact (R := R) m F = 0 ↔
      ∀ e, localContactOrder d e < m → F.coeff e = 0 :=
  filterSupport_eq_zero_iff _ F
def SatisfiesLocalConstraints (m : ℕ) (center received : R)
    (Q : DifferentialPolynomial R d) : Prop :=
  localConstraintAt m center received Q = 0
theorem satisfiesLocalConstraints_iff_coeff_eq_zero
    (m : ℕ) (center received : R) (Q : DifferentialPolynomial R d) :
    SatisfiesLocalConstraints m center received Q ↔
      ∀ e, localContactOrder d e < m →
        (unscaledLocalSubstitution d center received Q).coeff e = 0 :=
  projectLowContact_eq_zero_iff m _

end ReedSolomon.HiddenDerivative

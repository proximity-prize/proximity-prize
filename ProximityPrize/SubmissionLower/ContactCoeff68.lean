import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Constraint68
set_option Elab.async false
namespace ReedSolomon.HiddenDerivative
open MvPolynomial
variable {R : Type*} [CommRing R] {d : ℕ}
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Zhe Zheng, Quang Dao, Justin Thaler
-/
-- Adapted from ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/Local/ConstraintMap.lean
theorem coeff_projectLowContact (m : ℕ) (F : LocalPolynomial R d)
    (e : LocalVariable d →₀ ℕ) :
    (projectLowContact (R := R) m F).coeff e =
      if localContactOrder d e < m then F.coeff e else 0 :=
  coeff_weightedTruncation _ m F e
end ReedSolomon.HiddenDerivative

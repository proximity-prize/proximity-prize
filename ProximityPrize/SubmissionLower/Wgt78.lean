import ProximityPrize.SubmissionLower.SourceCol68
import ProximityPrize.SubmissionLower.JetWeights68
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Kai Zhe Zheng
-/
-- Adapted from ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/Index.lean
open PolynomialDifferential

namespace ReedSolomon.HiddenDerivative



variable {R V : Type*} {d D A m M W : ℕ}
theorem weight_differentialWeight_eq (D : ℕ) (u : JetVariable d →₀ ℕ) :
    Finsupp.weight (differentialWeight D) u =
      u none + ∑ j : Fin (d + 1), (D - j.val) * u (some j) := by
  classical
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_option, differentialWeight,
    mul_comm]
theorem weight_le_add_mul_totalJetDegree (D : ℕ) (u : JetVariable d →₀ ℕ) :
    Finsupp.weight (differentialWeight D) u ≤ u none + D * totalJetDegree u := by
  rw [weight_differentialWeight_eq, totalJetDegree_eq_sum, Finset.mul_sum]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    _

end ReedSolomon.HiddenDerivative

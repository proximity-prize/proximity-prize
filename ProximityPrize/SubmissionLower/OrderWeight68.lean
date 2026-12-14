import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.JetTypes68
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Zhe Zheng, Quang Dao
-/
-- Adapted from ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/Space.lean
open PolynomialDifferential

namespace ReedSolomon.HiddenDerivative

noncomputable section

variable {d : ℕ}
/-- The derivative-order weight: `X` has weight zero and `Y_j` has weight `j`. -/
def jetDerivativeWeight : JetVariable d → ℕ
  | none => 0
  | some j => j.val

end
end ReedSolomon.HiddenDerivative

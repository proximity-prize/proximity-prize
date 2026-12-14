import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Agree68
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/Data/CodingTheory/ReedSolomon/Agreement.lean
namespace ReedSolomon

noncomputable section

open Polynomial
@[simp] theorem mem_polynomialAgreementSet
    {F ι : Type*} [Semiring F] [DecidableEq F] [Fintype ι]
    (domain : ι ↪ F) (received : ι → F) (P : (Polynomial F)) (i : ι) :
    i ∈ polynomialAgreementSet domain received P ↔ P.eval (domain i) = received i := by
  simp [polynomialAgreementSet]

end
end ReedSolomon

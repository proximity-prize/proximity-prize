import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Agree68
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/Data/CodingTheory/ReedSolomon/AgreementList.lean
namespace ReedSolomon

noncomputable section

open Polynomial

/-- The complete Reed–Solomon agreement list over an arbitrary field.

`domain` embeds the `n` coordinate indices as distinct evaluation points, `received` is the word
being decoded, `k` is the message dimension, and `A` is an integral agreement threshold. -/
def closePolynomialSet {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (domain : Fin n ↪ F) (received : Fin n → F) (k A : ℕ) : Set (Polynomial F) :=
  {P | P.degree < k ∧ A ≤ (polynomialAgreementSet domain received P).card}

end
end ReedSolomon

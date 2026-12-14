import ProximityPrize.SubmissionLower.WeightedSimplex68
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2026 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser
-/
-- Adapted from Mathlib/Data/Sym/NatCard.lean with the lower benchmark import.
open Nat

variable (α : Type*)

namespace Sym
theorem natCard_sym_eq_multichoose [Fintype α] (k : ℕ) :
    Nat.card (Sym α k) = multichoose (Nat.card α) k := by
  classical
  simp_rw [Nat.card_eq_fintype_card]
  exact card_sym_eq_multichoose _ _
end Sym

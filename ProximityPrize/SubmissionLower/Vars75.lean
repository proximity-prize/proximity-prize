import ProximityPrize.SubmissionLower.Vars68
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
namespace MvPolynomial
open Finsupp
variable {σ R : Type*} [CommSemiring R]
/-
Copyright (c) 2023 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser
-/
-- Adapted from Mathlib/RingTheory/MvPolynomial/Ideal.lean with the lower benchmark import.
variable (σ R) in
lemma fg_idealOfVars [Finite σ] : (idealOfVars σ R).FG :=
  Submodule.fg_span <| Set.finite_range _
theorem monomial_mem_pow_idealOfVars_iff (n : ℕ) (x : σ →₀ ℕ) {r : R} (h : r ≠ 0) :
    monomial x r ∈ idealOfVars σ R ^ n ↔ n ≤ degree x := by
  classical
  grind only [mem_pow_idealOfVars_iff, mem_support_iff, coeff_monomial]
end MvPolynomial

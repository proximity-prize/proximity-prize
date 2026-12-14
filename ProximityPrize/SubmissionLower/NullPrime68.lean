import ProximityPrize.SubmissionLower.NullRad68
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2021 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
-- Adapted from Mathlib/RingTheory/Nullstellensatz.lean with the lower benchmark import.
open Ideal

noncomputable section

namespace MvPolynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable {σ : Type*}
variable [IsAlgClosed K] [Finite σ]
@[simp high] -- This needs to fire before `vanishingIdeal_zeroLocus_eq_radical`
theorem IsPrime.vanishingIdeal_zeroLocus (P : Ideal (MvPolynomial σ k)) [h : P.IsPrime] :
    vanishingIdeal k (zeroLocus K P) = P :=
  Trans.trans (vanishingIdeal_zeroLocus_eq_radical P) h.radical

end MvPolynomial

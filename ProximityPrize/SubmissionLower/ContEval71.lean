import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2023 Ruben Van de Velde. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ruben Van de Velde
-/
-- Adapted from Mathlib/Topology/Algebra/MvPolynomial.lean with the lower benchmark import.
variable {R σ : Type*} [TopologicalSpace R] [CommSemiring R] [IsTopologicalSemiring R]
  (p : MvPolynomial σ R)

theorem MvPolynomial.continuous_eval : Continuous fun x ↦ eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp; exact continuous_const
  | add a b ha hb => simp only [map_add]; exact ha.add hb
  | mul_X a i ha => simp only [map_mul, eval_X]; exact ha.mul (continuous_apply i)

import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2025 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Adapted from Mathlib/Algebra/Polynomial/Degree/IsMonicOfDegree.lean with the lower benchmark import.
namespace Polynomial

variable {R : Type*}

section Semiring

variable [Semiring R]

/-- This says that `p` has `natDegree` `n` and is monic. -/
@[mk_iff isMonicOfDegree_iff']
structure IsMonicOfDegree (p : (Polynomial R)) (n : ℕ) : Prop where
  natDegree_eq : p.natDegree = n
  monic : p.Monic

lemma IsMonicOfDegree.add_right {p q : Polynomial R} {n : ℕ} (hp : IsMonicOfDegree p n)
    (hq : q.natDegree < n) : IsMonicOfDegree (p + q) n := by
  rw [← hp.natDegree_eq] at hq
  exact ⟨(natDegree_add_eq_left_of_natDegree_lt hq).trans hp.natDegree_eq,
    hp.monic.add_of_left (degree_lt_degree hq)⟩
end Semiring
end Polynomial

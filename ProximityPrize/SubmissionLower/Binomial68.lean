import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
open Nat
/-
Copyright (c) 2024 Fangming Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fangming Li, Jujian Zhang
-/
-- Adapted from Mathlib/RingTheory/Polynomial/HilbertPoly.lean with the lower benchmark import.
variable (F : Type*) [Field F]

namespace Polynomial

/--
For any field `F` and natural numbers `d` and `k`, `Polynomial.preHilbertPoly F d k`
is defined as `(d.factorial : F)⁻¹ • ((ascPochhammer F d).comp (X - (C (k : F)) + 1))`.
This is the most basic form of Hilbert polynomials. `Polynomial.preHilbertPoly ℚ d 0`
is exactly the Hilbert polynomial of the polynomial ring `ℚ[X_0,...,X_d]` viewed as
a graded module over itself. In fact, `Polynomial.preHilbertPoly F d k` is the
same as `Polynomial.hilbertPoly ((X : F[X]) ^ k) (d + 1)` for any field `F` and
`d k : ℕ` (see the lemma `Polynomial.hilbertPoly_X_pow_succ`). See also the lemma
`Polynomial.preHilbertPoly_eq_choose_add_sub`, which states that if `CharZero F`,
then for any `d k n : ℕ` with `k ≤ n + d`, `(Polynomial.preHilbertPoly F d k).eval (n : F)`
equals `(n + d - k).choose d`.
-/
noncomputable def preHilbertPoly (d k : ℕ) : F[X] :=
  (d.factorial : F)⁻¹ • ((ascPochhammer F d).comp (Polynomial.X - (C (k : F)) + 1))

lemma natDegree_preHilbertPoly [CharZero F] (d k : ℕ) :
    (preHilbertPoly F d k).natDegree = d := by
  have hne : (d ! : F) ≠ 0 := by norm_cast; positivity
  rw [preHilbertPoly, natDegree_smul _ (inv_ne_zero hne), natDegree_comp, ascPochhammer_natDegree,
    add_comm_sub, ← C_1, ← map_sub, natDegree_add_C, natDegree_X, mul_one]

lemma preHilbertPoly_eq_choose_add_sub [CharZero F] (d : ℕ) {k n : ℕ} (hkn : k ≤ n + d) :
    (preHilbertPoly F d k).eval (n : F) = (n + d - k).choose d := by
  have : (d ! : F) ≠ 0 := by norm_cast; positivity
  rcases le_or_gt k n with h | h
  · calc
    _ = (↑d !)⁻¹ * eval (↑(n - k + 1)) (ascPochhammer F d) := by simp [cast_sub h, preHilbertPoly]
    _ = (n + d - k).choose d := by
      rw [ascPochhammer_nat_eq_natCast_ascFactorial]
      simp [field, ascFactorial_eq_factorial_mul_choose, Nat.sub_add_comm h]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simpa [preHilbertPoly] using
      Or.inr ⟨k - n - 1, by omega, by rw [Nat.sub_sub, Nat.cast_sub h]; push_cast; ring⟩
end Polynomial

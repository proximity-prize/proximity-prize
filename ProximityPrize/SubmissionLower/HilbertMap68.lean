import ProximityPrize.SubmissionLower.HilbertPoly68
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/ToMathlib/RingTheory/MvPolynomial/AffineHilbertAlgHom.lean for the lower benchmark.

noncomputable section

open Filter Polynomial

namespace MvPolynomial

section Aeval

variable {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- Let `T : ℕ → Submodule R S` be monotone with `1 ∈ T 0`, and suppose that multiplication by
each `y i` maps `T M` into `T (M + c)`. Then `aeval y q ∈ T (c * N)` for every `q` of total degree
at most `N`.

Each monomial `r • ∏ i, y i ^ e i` is reached from `1 ∈ T 0` by `∑ i, e i` multiplications by the
`y i`, which lands in `T (c * ∑ i, e i)`, and `∑ i, e i ≤ N`. The hypothesis `1 ∈ T 0` is needed
for the constant term. -/
theorem aeval_mem_of_forall_mul_mem (y : σ → S) {T : ℕ → Submodule R S} (hT : Monotone T)
    (h1 : (1 : S) ∈ T 0) {c : ℕ} (hmul : ∀ i M t, t ∈ T M → y i * t ∈ T (M + c))
    {q : MvPolynomial σ R} {N : ℕ} (hq : q.totalDegree ≤ N) : aeval y q ∈ T (c * N) := by
  classical
  have hpow : ∀ i n M t, t ∈ T M → y i ^ n * t ∈ T (M + c * n) := by
    intro i n
    induction n with
    | zero => intro M t ht; simpa using ht
    | succ n ih =>
      intro M t ht
      rw [pow_succ', mul_assoc, Nat.mul_succ, ← Nat.add_assoc]
      exact hmul i _ _ (ih M t ht)
  have hprod : ∀ (e : σ →₀ ℕ) (s : Finset σ) M t, t ∈ T M →
      (∏ i ∈ s, y i ^ e i) * t ∈ T (M + c * ∑ i ∈ s, e i) := by
    intro e s
    induction s using Finset.induction_on with
    | empty => intro M t ht; simpa using ht
    | insert j s hj ih =>
      intro M t ht
      rw [Finset.prod_insert hj, Finset.sum_insert hj, mul_assoc, Nat.mul_add,
        Nat.add_comm (c * e j), ← Nat.add_assoc]
      exact hpow j (e j) _ _ (ih M t ht)
  rw [q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun e he ↦ ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have h := hprod e e.support 0 1 h1
  rw [mul_one, Nat.zero_add] at h
  exact hT (Nat.mul_le_mul_left c ((le_totalDegree he).trans hq)) h

end Aeval

variable {k σ τ : Type*} [Field k] {I : Ideal (MvPolynomial σ k)} {J : Ideal (MvPolynomial τ k)}

/-- If an algebra map `g` sends the class of every variable into the `c`-th piece of the
filtration, then it sends the `N`-th piece into the `(c * N)`-th piece. The filtration is
multiplicative (`mul_mem_quotientDegreeLE`), and a class of total degree at most `N` is a
polynomial of degree at most `N` in the classes of the variables. -/
theorem map_mem_quotientDegreeLE (g : (MvPolynomial τ k ⧸ J) →ₐ[k] (MvPolynomial σ k ⧸ I))
    {c : ℕ} (hc : ∀ i, g (Ideal.Quotient.mk J (MvPolynomial.X i)) ∈ quotientDegreeLE I c) {N : ℕ}
    {x : MvPolynomial τ k ⧸ J} (hx : x ∈ quotientDegreeLE J N) :
    g x ∈ quotientDegreeLE I (c * N) := by
  obtain ⟨q, hq, rfl⟩ := mem_quotientDegreeLE.mp hx
  have hg : g (Ideal.Quotient.mk J q) = aeval (fun i ↦ g (Ideal.Quotient.mk J (MvPolynomial.X i))) q :=
    DFunLike.congr_fun (aeval_unique (g.comp (Ideal.Quotient.mkₐ k J))) q
  rw [hg]
  exact aeval_mem_of_forall_mul_mem _ (quotientDegreeLE_mono I) (one_mem_quotientDegreeLE I 0)
    (fun i M _ ht ↦ Nat.add_comm c M ▸ mul_mem_quotientDegreeLE (hc i) ht) hq

end MvPolynomial

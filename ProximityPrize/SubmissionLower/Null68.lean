import ProximityPrize.SubmissionLower.ZeroBase68
import ProximityPrize.SubmissionLower.Minimal68
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/ToMathlib/RingTheory/Nullstellensatz.lean for the lower benchmark.

namespace MvPolynomial

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]

/-- A point `x` is a zero of the ideal `I` exactly when `I` lies in the kernel of evaluation at
`x`. -/
theorem mem_zeroLocus_iff_le_ker_aeval {I : Ideal (MvPolynomial σ k)} {x : σ → K} :
    x ∈ zeroLocus K I ↔ I ≤ RingHom.ker (aeval x) :=
  Iff.rfl

/-- The zero locus of a sum of ideals is the intersection of their zero loci. -/
theorem zeroLocus_sup (I J : Ideal (MvPolynomial σ k)) :
    zeroLocus K (I ⊔ J) = zeroLocus K I ∩ zeroLocus K J := by
  ext x
  simp only [Set.mem_inter_iff, mem_zeroLocus_iff_le_ker_aeval, sup_le_iff]

/-- Adding one generator `f` to an ideal `I` cuts its zero locus by the equation `f = 0`. -/
theorem mem_zeroLocus_sup_span_singleton_iff {I : Ideal (MvPolynomial σ k)}
    {f : MvPolynomial σ k} {x : σ → K} :
    x ∈ zeroLocus K (I ⊔ Ideal.span {f}) ↔ x ∈ zeroLocus K I ∧ aeval x f = 0 := by
  rw [zeroLocus_sup, Set.mem_inter_iff, zeroLocus_span]
  simp

variable [Finite σ]

/-- Every zero `x` of the ideal `I` at which `s` does not vanish is a zero of some minimal prime
over `I` retained by `s`, that is, of some minimal prime that does not contain `s`.

The point `x` may have coordinates in any field extension `K` of `k`; `K` need not be
algebraically closed. The hypothesis `aeval x s ≠ 0` is needed: for `I = Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1}`
in two variables and `s = MvPolynomial.X 0`, the only retained minimal prime is the ideal of the line
`MvPolynomial.X 1 = 0`, and the zero `(0, 1)` of `I` does not lie on it. -/
theorem exists_retainedMinimalPrime_of_mem_zeroLocus
    (I : Ideal (MvPolynomial σ k)) (s : MvPolynomial σ k) (x : σ → K)
    (hx : x ∈ zeroLocus K I) (hs : aeval x s ≠ 0) :
    ∃ P ∈ I.retainedMinimalPrimes s, x ∈ zeroLocus K P := by
  have : (RingHom.ker (aeval (R := k) x)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨P, hP, hPx⟩ :=
    Ideal.exists_mem_retainedMinimalPrimes_le (Q := RingHom.ker (aeval (R := k) x))
      (mem_zeroLocus_iff_le_ker_aeval.mp hx) hs
  exact ⟨P, hP, mem_zeroLocus_iff_le_ker_aeval.mpr hPx⟩

/-- The points of the zero locus of `I` at which `s` does not vanish are exactly the points, at
which `s` does not vanish, of the zero loci of the minimal primes over `I` retained by `s`. The
field extension `K` is arbitrary. -/
theorem mem_zeroLocus_and_eval_ne_zero_iff_retained
    (I : Ideal (MvPolynomial σ k)) (s : MvPolynomial σ k) (x : σ → K) :
    (x ∈ zeroLocus K I ∧ aeval x s ≠ 0) ↔
      ∃ P ∈ I.retainedMinimalPrimes s, x ∈ zeroLocus K P ∧ aeval x s ≠ 0 := by
  constructor
  · rintro ⟨hx, hs⟩
    obtain ⟨P, hP, hxP⟩ := exists_retainedMinimalPrime_of_mem_zeroLocus I s x hx hs
    exact ⟨P, hP, hxP, hs⟩
  · rintro ⟨P, hP, hx, hs⟩
    exact ⟨zeroLocus_anti_mono (Ideal.mem_retainedMinimalPrimes.mp hP).1.le hx, hs⟩

/-- Adding the equation `f = 0` to a zero locus, at points where `s` does not vanish, is described
by the retained minimal primes of the ideal sum `I ⊔ Ideal.span {f}`: a point `x` with
`aeval x s ≠ 0` is a zero of `I` and of `f` exactly when it is a zero of one of those primes.

No hypothesis relates `f` to `I`. If `f ∈ I`, the cut is `I` itself; if `f` is a unit, the ideal
sum is `⊤`, it has no minimal primes, and both sides are false. -/
theorem mem_zeroLocus_and_cut_iff_retained
    (I : Ideal (MvPolynomial σ k)) (s f : MvPolynomial σ k) (x : σ → K) :
    (x ∈ zeroLocus K I ∧ aeval x f = 0 ∧ aeval x s ≠ 0) ↔
      ∃ P ∈ (I ⊔ Ideal.span {f}).retainedMinimalPrimes s,
        x ∈ zeroLocus K P ∧ aeval x s ≠ 0 := by
  rw [← mem_zeroLocus_and_eval_ne_zero_iff_retained, mem_zeroLocus_sup_span_singleton_iff,
    and_assoc]

end MvPolynomial

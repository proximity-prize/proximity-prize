import ProximityPrize.SubmissionLower.Minimal68
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/ToMathlib/RingTheory/Ideal/CutFamily.lean for the lower benchmark.

noncomputable section

namespace Ideal

variable {R : Type*} [CommSemiring R] [IsNoetherianRing R]

/-- One simultaneous retained cut of a finite family of ideals: the union over `P ∈ Ps` of the
minimal primes of `P ⊔ span {f}` that do not contain `s`.

Members of `Ps` containing `s` contribute nothing, and neither does a member for which
`P ⊔ span {f} = ⊤`. Children of different parents may coincide; the union counts them once. -/
def retainedCutFamily (Ps : Finset (Ideal R)) (s f : R) : Finset (Ideal R) := by
  classical
  exact Ps.biUnion fun P ↦ (P ⊔ span {f}).retainedMinimalPrimes s

/-- An ideal belongs to the retained cut family exactly when it is a retained minimal prime of the
cut of some member of `Ps`. -/
@[simp]
theorem mem_retainedCutFamily {Ps : Finset (Ideal R)} {s f : R} {Q : Ideal R} :
    Q ∈ retainedCutFamily Ps s f ↔ ∃ P ∈ Ps, Q ∈ (P ⊔ span {f}).retainedMinimalPrimes s := by
  classical
  simp [retainedCutFamily]

/-- Every member `Q` of a retained cut family is a prime containing a member of `Ps` and `f`, and
not containing `s`. No hypothesis on `Ps` is needed, because minimal primes are prime. -/
theorem of_mem_retainedCutFamily {Ps : Finset (Ideal R)} {s f : R} {Q : Ideal R}
    (hQ : Q ∈ retainedCutFamily Ps s f) :
    Q.IsPrime ∧ (∃ P ∈ Ps, P ≤ Q) ∧ f ∈ Q ∧ s ∉ Q := by
  obtain ⟨P, hP, hQ⟩ := mem_retainedCutFamily.mp hQ
  obtain ⟨hmin, hs⟩ := mem_retainedMinimalPrimes.mp hQ
  exact ⟨hmin.isPrime, ⟨P, hP, le_sup_left.trans hmin.le⟩,
    hmin.le (mem_sup_right (mem_span_singleton_self f)), hs⟩

/-- Cutting a family of primes that avoid `s` by an element `f` contained in all of them changes
nothing: the only retained minimal prime of `P ⊔ span {f} = P` is `P`.

The hypothesis `s ∉ P` is needed: a prime containing `s` is dropped. Primality is needed so that
`P` is its own unique minimal prime. -/
theorem retainedCutFamily_of_forall_mem {Ps : Finset (Ideal R)} {s f : R}
    (h : ∀ P ∈ Ps, P.IsPrime ∧ s ∉ P ∧ f ∈ P) : retainedCutFamily Ps s f = Ps := by
  ext Q
  rw [mem_retainedCutFamily]
  constructor
  · rintro ⟨P, hP, hQ⟩
    obtain ⟨hprime, -, hf⟩ := h P hP
    rw [sup_eq_left.mpr ((span_singleton_le_iff_mem P).mpr hf), mem_retainedMinimalPrimes,
      minimalPrimes_eq_subsingleton_self] at hQ
    exact hQ.1 ▸ hP
  · intro hQ
    obtain ⟨hprime, hs, hf⟩ := h Q hQ
    refine ⟨Q, hQ, mem_retainedMinimalPrimes.mpr ⟨?_, hs⟩⟩
    rw [sup_eq_left.mpr ((span_singleton_le_iff_mem Q).mpr hf),
      minimalPrimes_eq_subsingleton_self]
    rfl

/-- Successive retained cuts of a finite family of ideals by the elements of `cuts`, in order,
always keeping only minimal primes that do not contain the fixed element `s`. -/
def iteratedRetainedCutFamily (Ps : Finset (Ideal R)) (s : R) : List R → Finset (Ideal R)
  | [] => Ps
  | f :: cuts => iteratedRetainedCutFamily (retainedCutFamily Ps s f) s cuts

/-- With no cuts the iterated family is the starting family. -/
@[simp]
theorem iteratedRetainedCutFamily_nil (Ps : Finset (Ideal R)) (s : R) :
    iteratedRetainedCutFamily Ps s [] = Ps := rfl

/-- Cutting by `f :: cuts` is one retained cut by `f` followed by the cuts in `cuts`. -/
@[simp]
theorem iteratedRetainedCutFamily_cons (Ps : Finset (Ideal R)) (s f : R) (cuts : List R) :
    iteratedRetainedCutFamily Ps s (f :: cuts) =
      iteratedRetainedCutFamily (retainedCutFamily Ps s f) s cuts := rfl

/-- Cutting by `cuts₁ ++ cuts₂` is cutting by `cuts₁` and then by `cuts₂`. -/
theorem iteratedRetainedCutFamily_append (Ps : Finset (Ideal R)) (s : R) (cuts₁ cuts₂ : List R) :
    iteratedRetainedCutFamily Ps s (cuts₁ ++ cuts₂) =
      iteratedRetainedCutFamily (iteratedRetainedCutFamily Ps s cuts₁) s cuts₂ := by
  induction cuts₁ generalizing Ps with
  | nil => rfl
  | cons f cuts₁ ih => exact ih _

/-- If every member of `Ps` is prime, so is every member of the iterated family.

After at least one cut the members are minimal primes and the hypothesis is not used; for
`cuts = []` the family is `Ps` itself, so the hypothesis cannot be dropped. -/
theorem isPrime_of_mem_iteratedRetainedCutFamily {Ps : Finset (Ideal R)}
    (hprime : ∀ P ∈ Ps, P.IsPrime) (s : R) (cuts : List R) {Q : Ideal R}
    (hQ : Q ∈ iteratedRetainedCutFamily Ps s cuts) : Q.IsPrime := by
  induction cuts generalizing Ps with
  | nil => exact hprime Q hQ
  | cons f cuts ih => exact ih (fun P hP ↦ (of_mem_retainedCutFamily hP).1) hQ

/-- If no member of `Ps` contains `s`, no member of the iterated family does.

After at least one cut the members are retained minimal primes and the hypothesis is not used; for
`cuts = []` the family is `Ps` itself. -/
theorem notMem_of_mem_iteratedRetainedCutFamily {Ps : Finset (Ideal R)} {s : R}
    (hopen : ∀ P ∈ Ps, s ∉ P) (cuts : List R) {Q : Ideal R}
    (hQ : Q ∈ iteratedRetainedCutFamily Ps s cuts) : s ∉ Q := by
  induction cuts generalizing Ps with
  | nil => exact hopen Q hQ
  | cons f cuts ih => exact ih (fun P hP ↦ (of_mem_retainedCutFamily hP).2.2.2) hQ

/-- Every member of the iterated family contains a member of `Ps` and every element of `cuts`.
No hypothesis is needed. -/
theorem exists_le_of_mem_iteratedRetainedCutFamily {Ps : Finset (Ideal R)} {s : R}
    {cuts : List R} {Q : Ideal R} (hQ : Q ∈ iteratedRetainedCutFamily Ps s cuts) :
    ∃ P ∈ Ps, P ≤ Q ∧ ∀ f ∈ cuts, f ∈ Q := by
  induction cuts generalizing Ps with
  | nil => exact ⟨Q, hQ, le_rfl, by simp⟩
  | cons f cuts ih =>
      obtain ⟨J, hJ, hJQ, hcuts⟩ := ih hQ
      obtain ⟨-, ⟨P, hP, hPJ⟩, hfJ, -⟩ := of_mem_retainedCutFamily hJ
      refine ⟨P, hP, hPJ.trans hJQ, ?_⟩
      rintro g (_ | ⟨_, hg⟩)
      exacts [hJQ hfJ, hcuts g hg]

/-- The covering property. Let `Q` be a prime not containing `s` that contains a member `P` of
`Ps` and every element of `cuts`. Then some member `J` of the iterated family satisfies
`P ≤ J ≤ Q`.

At each step `Q` contains the cut of the current member, so it contains a retained minimal prime
of that cut (`Ideal.exists_mem_retainedMinimalPrimes_le`). The hypothesis `s ∉ Q` guarantees
coverage; retained primes can also lie below primes containing `s`. A cut not in `Q` gives
children not below `Q`. No hypothesis on `Ps` is needed. -/
theorem exists_mem_iteratedRetainedCutFamily_le {Ps : Finset (Ideal R)} {s : R} {cuts : List R}
    {P Q : Ideal R} [Q.IsPrime] (hP : P ∈ Ps) (hPQ : P ≤ Q) (hsQ : s ∉ Q)
    (hcuts : ∀ f ∈ cuts, f ∈ Q) :
    ∃ J ∈ iteratedRetainedCutFamily Ps s cuts, P ≤ J ∧ J ≤ Q := by
  induction cuts generalizing Ps P with
  | nil => exact ⟨P, hP, le_rfl, hPQ⟩
  | cons f cuts ih =>
      have hcut : P ⊔ span {f} ≤ Q :=
        sup_le hPQ ((span_singleton_le_iff_mem Q).mpr (hcuts f List.mem_cons_self))
      obtain ⟨P₁, hP₁, hP₁Q⟩ := exists_mem_retainedMinimalPrimes_le hcut hsQ
      obtain ⟨J, hJ, hP₁J, hJQ⟩ := ih (mem_retainedCutFamily.mpr ⟨P, hP, hP₁⟩) hP₁Q
        (fun g hg ↦ hcuts g (List.mem_cons_of_mem f hg))
      exact ⟨J, hJ, le_sup_left.trans ((mem_retainedMinimalPrimes.mp hP₁).1.le.trans hP₁J), hJQ⟩

/-- Let every member of `Ps` be prime and let `P ∈ Ps`. Every minimal prime of
`P ⊔ span {f | f ∈ cuts}` that does not contain `s` is a member of the iterated family.

By the covering property such a minimal prime `Q` contains a member `J ⊇ P` that contains every
cut; `J` is prime, so minimality forces `J = Q`. The reverse inclusion fails in general; see the
module docstring. Primality of `Ps` is used only for `cuts = []`, where the member `J` is taken
from `Ps` itself. -/
theorem retainedMinimalPrimes_subset_iteratedRetainedCutFamily {Ps : Finset (Ideal R)}
    (hprime : ∀ P ∈ Ps, P.IsPrime) {P : Ideal R} (hP : P ∈ Ps) (s : R) (cuts : List R) :
    (P ⊔ span {f | f ∈ cuts}).retainedMinimalPrimes s ⊆ iteratedRetainedCutFamily Ps s cuts := by
  intro Q hQ
  obtain ⟨hmin, hsQ⟩ := mem_retainedMinimalPrimes.mp hQ
  have := hmin.isPrime
  have hcutsQ : ∀ f ∈ cuts, f ∈ Q := fun f hf ↦
    hmin.le (mem_sup_right (subset_span (by exact hf)))
  obtain ⟨J, hJ, hPJ, hJQ⟩ :=
    exists_mem_iteratedRetainedCutFamily_le hP (le_sup_left.trans hmin.le) hsQ hcutsQ
  obtain ⟨-, -, -, hcutsJ⟩ := exists_le_of_mem_iteratedRetainedCutFamily hJ
  have hJprime := isPrime_of_mem_iteratedRetainedCutFamily hprime s cuts hJ
  have hle : P ⊔ span {f | f ∈ cuts} ≤ J := sup_le hPJ (span_le.mpr fun f hf ↦ hcutsJ f hf)
  rwa [← le_antisymm hJQ (hmin.2 ⟨hJprime, hle⟩ hJQ)]

variable {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]

/-- A nonnegative weight `w` on ideals whose total over the retained children of each member of
`Ps` is at most its value on that member does not increase under the simultaneous cut.

Nonnegativity is needed because children of different parents may coincide, and the union then
counts them once; the proof bounds the sum over the union by the sum of the sums. -/
theorem sum_retainedCutFamily_le (w : Ideal R → M) (hw : ∀ Q, 0 ≤ w Q) (Ps : Finset (Ideal R))
    (s f : R) (hchild : ∀ P ∈ Ps, ∑ Q ∈ (P ⊔ span {f}).retainedMinimalPrimes s, w Q ≤ w P) :
    ∑ Q ∈ retainedCutFamily Ps s f, w Q ≤ ∑ P ∈ Ps, w P := by
  classical
  have hunion : ∀ {S T : Finset (Ideal R)}, ∑ Q ∈ S ⊔ T, w Q ≤ ∑ Q ∈ S, w Q + ∑ Q ∈ T, w Q :=
    fun {S T} ↦ by
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun Q _ ↦ hw Q)
  have hbiUnion := Finset.apply_sup_le_sum (f := fun T : Finset (Ideal R) ↦ ∑ Q ∈ T, w Q)
    Finset.sum_empty hunion (s := fun P ↦ (P ⊔ span {f}).retainedMinimalPrimes s) Ps
  rw [Finset.sup_eq_biUnion] at hbiUnion
  have hfam : ∑ Q ∈ retainedCutFamily Ps s f, w Q ≤
      ∑ P ∈ Ps, ∑ Q ∈ (P ⊔ span {f}).retainedMinimalPrimes s, w Q := by
    convert hbiUnion using 2
    ext Q
    simp
  exact hfam.trans (Finset.sum_le_sum hchild)

/-- A nonnegative weight `w` on ideals that does not increase under one retained cut of a prime by
any element of `cuts` does not increase along the iterated family, starting from a family of
primes.

The step hypothesis is only required at primes, because every member after the first cut is
prime; primality of `Ps` makes it apply to the first cut as well. -/
theorem sum_iteratedRetainedCutFamily_le (w : Ideal R → M) (hw : ∀ Q, 0 ≤ w Q)
    {Ps : Finset (Ideal R)} (hprime : ∀ P ∈ Ps, P.IsPrime) (s : R) (cuts : List R)
    (hstep : ∀ P : Ideal R, P.IsPrime → ∀ f ∈ cuts,
      ∑ Q ∈ (P ⊔ span {f}).retainedMinimalPrimes s, w Q ≤ w P) :
    ∑ Q ∈ iteratedRetainedCutFamily Ps s cuts, w Q ≤ ∑ P ∈ Ps, w P := by
  induction cuts generalizing Ps with
  | nil => exact le_rfl
  | cons f cuts ih =>
      exact (ih (fun P hP ↦ (of_mem_retainedCutFamily hP).1)
        (fun P hP g hg ↦ hstep P hP g (List.mem_cons_of_mem f hg))).trans
        (sum_retainedCutFamily_le w hw Ps s f fun P hP ↦
          hstep P (hprime P hP) f List.mem_cons_self)

end Ideal

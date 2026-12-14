import ProximityPrize.SubmissionLower.DoubleBase68
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/ToMathlib/Combinatorics/Enumerative/DoubleCounting.lean for the lower benchmark.

namespace Finset
section
open Function
variable {R α β : Type*} (r : α → β → Prop) {s : Finset α} {t : Finset β} {m n : ℕ}
-- From Mathlib/Combinatorics/Enumerative/DoubleCounting.lean
section OrderedSemiring
variable [Semiring R] [PartialOrder R] [IsOrderedRing R] {m n : R}

/-- **Double counting** argument.

Considering `r` as a bipartite graph, the LHS is a lower bound on the number of edges while the RHS
is an upper bound. -/
theorem card_nsmul_le_card_nsmul [∀ a b, Decidable (r a b)]
    (hm : ∀ a ∈ s, m ≤ #(t.bipartiteAbove r a))
    (hn : ∀ b ∈ t, #(s.bipartiteBelow r b) ≤ n) : #s • m ≤ #t • n :=
  calc
    _ ≤ ∑ a ∈ s, (#(t.bipartiteAbove r a) : R) := s.card_nsmul_le_sum _ _ hm
    _ = ∑ b ∈ t, (#(s.bipartiteBelow r b) : R) := by
      norm_cast; rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    _ ≤ _ := t.sum_le_card_nsmul _ _ hn
end OrderedSemiring
theorem card_mul_le_card_mul [∀ a b, Decidable (r a b)]
    (hm : ∀ a ∈ s, m ≤ #(t.bipartiteAbove r a))
    (hn : ∀ b ∈ t, #(s.bipartiteBelow r b) ≤ n) : #s * m ≤ #t * n :=
  card_nsmul_le_card_nsmul _ hm hn
end


variable {α β : Type*} (r : α → β → Prop)

/-- Deleting a finite set `u` from `t` removes at most `#u` of the elements of `t` related to
`a`: `#{b ∈ t | r a b} - #u ≤ #{b ∈ t \ u | r a b}`. No relation between `u` and `t` is assumed;
elements of `u` outside `t`, or not related to `a`, only make the bound weaker. -/
theorem card_bipartiteAbove_sub_card_le_card_bipartiteAbove_sdiff [DecidableEq β]
    (t u : Finset β) (a : α) [DecidablePred (r a)] :
    #(t.bipartiteAbove r a) - #u ≤ #((t \ u).bipartiteAbove r a) := by
  have h : (t \ u).bipartiteAbove r a = t.bipartiteAbove r a \ u := by
    ext b
    simp only [mem_bipartiteAbove, mem_sdiff]
    tauto
  rw [h]
  exact le_card_sdiff u _

/-- **Double counting after deletion.** If every `a ∈ s` is related to at least `A` elements of
`t`, then after deleting any finite set `u` the fibres over `t \ u` still carry at least
`#s * (A - #u)` incidences:

  `#s * (A - #u) ≤ ∑ b ∈ t \ u, #{a ∈ s | r a b}`.

No hypothesis relates `A` to `#u`. When `#u ≥ A` the left side is `0` because subtraction on `ℕ`
is truncated, and the statement holds trivially. The set `u` need not be contained in `t`. -/
theorem card_mul_sub_card_le_sum_card_bipartiteBelow_sdiff [DecidableEq β]
    [∀ a b, Decidable (r a b)] {s : Finset α} {t : Finset β} (u : Finset β) {A : ℕ}
    (hA : ∀ a ∈ s, A ≤ #(t.bipartiteAbove r a)) :
    #s * (A - #u) ≤ ∑ b ∈ t \ u, #(s.bipartiteBelow r b) := by
  calc
    #s * (A - #u) = ∑ _a ∈ s, (A - #u) := (sum_const_nat fun _ _ ↦ rfl).symm
    _ ≤ ∑ a ∈ s, #((t \ u).bipartiteAbove r a) := by
      refine sum_le_sum fun a ha ↦ ?_
      exact (Nat.sub_le_sub_right (hA a ha) _).trans
        (card_bipartiteAbove_sub_card_le_card_bipartiteAbove_sdiff r t u a)
    _ = ∑ b ∈ t \ u, #(s.bipartiteBelow r b) :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r

/-- **Double counting after deleting fewer than `k` elements.** If every `a ∈ s` is related to at
least `A` elements of `t`, `#u < k` and `k ≤ A`, then

  `#s * (A - k + 1) ≤ ∑ b ∈ t \ u, #{a ∈ s | r a b}`.

This follows from `card_mul_sub_card_le_sum_card_bipartiteBelow_sdiff`, since `#u ≤ k - 1`.

The hypothesis `k ≤ A` is needed because `A - k + 1` is at least `1` for every `k > A`, while no
incidences need survive. For `A = 0`, `k = 1`, `u = ∅` and the empty relation, the right side is
`0` and the left side is `#s`. -/
theorem card_mul_sub_add_one_le_sum_card_bipartiteBelow_sdiff [DecidableEq β]
    [∀ a b, Decidable (r a b)] {s : Finset α} {t : Finset β} (u : Finset β) {A k : ℕ}
    (hkA : k ≤ A) (hu : #u < k) (hA : ∀ a ∈ s, A ≤ #(t.bipartiteAbove r a)) :
    #s * (A - k + 1) ≤ ∑ b ∈ t \ u, #(s.bipartiteBelow r b) :=
  (Nat.mul_le_mul_left _ (by omega)).trans
    (card_mul_sub_card_le_sum_card_bipartiteBelow_sdiff r u hA)

/-- `card_mul_sub_card_le_sum_card_bipartiteBelow_sdiff` for `t = univ` in a finite type: if every
`a ∈ s` is related to at least `A` elements of `β`, then for every `u : Finset β`

  `#s * (A - #u) ≤ ∑ b ∈ uᶜ, #{a ∈ s | r a b}`. -/
theorem card_mul_sub_card_le_sum_compl_card_bipartiteBelow [Fintype β] [DecidableEq β]
    [∀ a b, Decidable (r a b)] {s : Finset α} (u : Finset β) {A : ℕ}
    (hA : ∀ a ∈ s, A ≤ #((univ : Finset β).bipartiteAbove r a)) :
    #s * (A - #u) ≤ ∑ b ∈ uᶜ, #(s.bipartiteBelow r b) := by
  simpa only [compl_eq_univ_sdiff] using
    card_mul_sub_card_le_sum_card_bipartiteBelow_sdiff r u hA

/-- `card_mul_sub_add_one_le_sum_card_bipartiteBelow_sdiff` for `t = univ` in a finite type: if
every `a ∈ s` is related to at least `A` elements of `β`, `#u < k` and `k ≤ A`, then

  `#s * (A - k + 1) ≤ ∑ b ∈ uᶜ, #{a ∈ s | r a b}`.

The hypothesis `k ≤ A` is needed for the reason given at
`card_mul_sub_add_one_le_sum_card_bipartiteBelow_sdiff`. -/
theorem card_mul_sub_add_one_le_sum_compl_card_bipartiteBelow [Fintype β] [DecidableEq β]
    [∀ a b, Decidable (r a b)] {s : Finset α} (u : Finset β) {A k : ℕ}
    (hkA : k ≤ A) (hu : #u < k)
    (hA : ∀ a ∈ s, A ≤ #((univ : Finset β).bipartiteAbove r a)) :
    #s * (A - k + 1) ≤ ∑ b ∈ uᶜ, #(s.bipartiteBelow r b) := by
  simpa only [compl_eq_univ_sdiff] using
    card_mul_sub_add_one_le_sum_card_bipartiteBelow_sdiff r u hkA hu hA

/-- **Double counting with element-dependent deletions.** Suppose that for each `a ∈ s` at most
`H` elements of `t` are exceptional, collected in `bad a`, and that `a` is related to every other
element of `t`. If every `b ∈ t` is related to at most `n` elements of `s`, then

  `#s * (#t - H) ≤ #t * n`.

The exceptional sets may differ from one `a` to another and may contain elements outside `t`; only
their cardinalities enter. No hypothesis relates `H` to `#t`: when `H ≥ #t` the left side is `0`
because subtraction on `ℕ` is truncated. The proof bounds `#(t.bipartiteAbove r a)` below by
`#(t \ bad a) ≥ #t - H` and applies Mathlib's `Finset.card_mul_le_card_mul`. -/
theorem card_mul_sub_le_card_mul_of_card_bad_le [∀ a b, Decidable (r a b)]
    {s : Finset α} {t : Finset β} (bad : α → Finset β) {H n : ℕ}
    (hbad : ∀ a ∈ s, #(bad a) ≤ H) (hcover : ∀ a ∈ s, ∀ b ∈ t, b ∉ bad a → r a b)
    (hn : ∀ b ∈ t, #(s.bipartiteBelow r b) ≤ n) :
    #s * (#t - H) ≤ #t * n := by
  classical
  refine card_mul_le_card_mul r (fun a ha ↦ ?_) hn
  calc
    #t - H ≤ #t - #(bad a) := Nat.sub_le_sub_left (hbad a ha) _
    _ ≤ #(t \ bad a) := le_card_sdiff _ _
    _ ≤ #(t.bipartiteAbove r a) := by
      refine card_le_card fun b hb ↦ ?_
      rw [mem_sdiff] at hb
      exact mem_filter.mpr ⟨hb.1, hcover a ha b hb.1 hb.2⟩

end Finset

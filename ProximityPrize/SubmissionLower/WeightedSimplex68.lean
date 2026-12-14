/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Zhe Zheng, Pratyush Mishra, Quang Dao
-/
import ProximityPrize.Benchmark.TargetLower
-- Adapted from ArkLib/Data/Finset/WeightedSimplex.lean at 151fd2944b7b7948d73e6d06cc738db5a5660aa0.
-- Extracted results for lower interpolation with benchmark imports.
set_option Elab.async false
/-
Copyright (c) 2021 Yaël Dillies, Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Bhavik Mehta, Huỳnh Trần Khanh, Stuart Presnell
-/
-- Adapted the stars and bars proof from Mathlib/Data/Sym/Card.lean.
open Finset Fintype Function Sum Nat

variable {α : Type*}

namespace Sym

section Sym

variable (α) (n : ℕ)

/-- Over `Fin (n + 1)`, the multisets of size `k + 1` containing `0` are equivalent to those of size
`k`, as demonstrated by respectively erasing or appending `0`. -/
protected def e1 {n k : ℕ} : { s : Sym (Fin (n + 1)) (k + 1) // ↑0 ∈ s } ≃ Sym (Fin n.succ) k where
  toFun s := s.1.erase 0 s.2
  invFun s := ⟨cons 0 s, mem_cons_self 0 s⟩
  left_inv s := by simp
  right_inv s := by simp

/-- The multisets of size `k` over `Fin n+2` not containing `0`
are equivalent to those of size `k` over `Fin n+1`,
as demonstrated by respectively decrementing or incrementing every element of the multiset.
-/
protected def e2 {n k : ℕ} : { s : Sym (Fin n.succ.succ) k // ↑0 ∉ s } ≃ Sym (Fin n.succ) k where
  toFun s := map (Fin.predAbove 0) s.1
  invFun s :=
    ⟨map (Fin.succAbove 0) s,
      (mt mem_map.1) (not_exists.2 fun t => not_and.2 fun _ => Fin.succAbove_ne _ t)⟩
  left_inv s := by
    ext1
    simp only [map_map]
    refine (Sym.map_congr fun v hv ↦ ?_).trans (map_id' _)
    exact Fin.succAbove_predAbove (ne_of_mem_of_not_mem hv s.2)
  right_inv s := by
    simp only [map_map, comp_apply, ← Fin.castSucc_zero, Fin.predAbove_succAbove, map_id']

theorem card_sym_fin_eq_multichoose : ∀ n k : ℕ, card (Sym (Fin n) k) = multichoose n k
  | n, 0 => by simp
  | 0, k + 1 => by rw [multichoose_zero_succ]; exact card_eq_zero
  | 1, k + 1 => by simp
  | n + 2, k + 1 => by
    rw [multichoose_succ_succ, ← card_sym_fin_eq_multichoose (n + 1) (k + 1),
      ← card_sym_fin_eq_multichoose (n + 2) k, add_comm (Fintype.card _), ← Fintype.card_sum]
    refine Fintype.card_congr (Equiv.symm ?_)
    apply (Sym.e1.symm.sumCongr Sym.e2.symm).trans
    apply Equiv.sumCompl

/-- For any fintype `α` of cardinality `n`, `card (Sym α k) = multichoose (card α) k`. -/
theorem card_sym_eq_multichoose (α : Type*) (k : ℕ) [Fintype α] [Fintype (Sym α k)] :
    card (Sym α k) = multichoose (card α) k := by
  rw [← card_sym_fin_eq_multichoose]
  exact card_congr (equivCongr (equivFin α))

/-- The *stars and bars* lemma: the cardinality of `Sym α k` is equal to
`Nat.choose (card α + k - 1) k`. -/
theorem card_sym_eq_choose {α : Type*} [Fintype α] (k : ℕ) [Fintype (Sym α k)] :
    card (Sym α k) = (card α + k - 1).choose k := by
  rw [card_sym_eq_multichoose, Nat.multichoose_eq]

end Sym

end Sym

namespace Finset

open scoped BigOperators

/-- The finite box of nonnegative vectors of weighted sum at most `W`. A zero-weight coordinate
still ranges from `0` to `W`; at an empty index type there is exactly one vector. -/
def natWeightedSimplex {σ : Type*} [Fintype σ] [DecidableEq σ]
    (w : σ → ℕ) (W : ℕ) : Finset (σ → ℕ) :=
  (Fintype.piFinset fun _ ↦ range (W + 1)).filter fun c ↦ ∑ i, w i * c i ≤ W

/-- The finite box of nonnegative vectors of weighted sum exactly `W`. With positive weights this
contains every vector of weight `W`; when a weight is zero the coordinate box remains part of the
definition. -/
def natWeightedSimplexShell {σ : Type*} [Fintype σ] [DecidableEq σ]
    (w : σ → ℕ) (W : ℕ) : Finset (σ → ℕ) :=
  (Fintype.piFinset fun _ ↦ range (W + 1)).filter fun c ↦ ∑ i, w i * c i = W

/-- Membership always implies the weighted budget, including with zero weights and `W = 0`. -/
theorem weightedSum_le_of_mem_natWeightedSimplex {σ : Type*} [Fintype σ] [DecidableEq σ]
    {w : σ → ℕ} {W : ℕ} {c : σ → ℕ} (hc : c ∈ natWeightedSimplex w W) :
    ∑ i, w i * c i ≤ W :=
  (mem_filter.mp hc).2

/-- The simplex grows with the budget. This holds for all weights, including zero weights,
because the coordinate box `[0, W]` also grows with `W`. -/
theorem natWeightedSimplex_mono {σ : Type*} [Fintype σ] [DecidableEq σ]
    (w : σ → ℕ) {W W' : ℕ} (hWW' : W ≤ W') :
    natWeightedSimplex w W ⊆ natWeightedSimplex w W' := by
  intro c hc
  simp only [natWeightedSimplex, mem_filter, Fintype.mem_piFinset, mem_range] at hc ⊢
  exact ⟨fun i => by have := hc.1 i; omega, hc.2.trans hWW'⟩

/-- With every weight positive, the weighted budget itself enforces the finite coordinate box.
For a zero weight this equivalence fails when that coordinate exceeds `W`. -/
theorem mem_natWeightedSimplex {σ : Type*} [Fintype σ] [DecidableEq σ]
    {w : σ → ℕ} (hw : ∀ i, w i ≠ 0) {W : ℕ} {c : σ → ℕ} :
    c ∈ natWeightedSimplex w W ↔ ∑ i, w i * c i ≤ W := by
  refine ⟨weightedSum_le_of_mem_natWeightedSimplex, fun hc ↦ mem_filter.mpr ⟨?_, hc⟩⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [mem_range]
  have hterm : w i * c i ≤ ∑ j, w j * c j :=
    single_le_sum (f := fun j ↦ w j * c j) (fun j _ ↦ Nat.zero_le _) (mem_univ i)
  have hcoord : c i ≤ w i * c i := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (hw i))
  omega

/-- With every weight positive, membership in the executable shell is exactly equality of the
weighted sum. A zero weight does not bound its coordinate, so the hypothesis is essential. -/
theorem mem_natWeightedSimplexShell {σ : Type*} [Fintype σ] [DecidableEq σ]
    {w : σ → ℕ} (hw : ∀ i, w i ≠ 0) {W : ℕ} {c : σ → ℕ} :
    c ∈ natWeightedSimplexShell w W ↔ ∑ i, w i * c i = W := by
  refine ⟨fun hc ↦ (mem_filter.mp hc).2, fun hc ↦ mem_filter.mpr ⟨?_, hc⟩⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [mem_range]
  have hterm : w i * c i ≤ ∑ j, w j * c j :=
    single_le_sum (f := fun j ↦ w j * c j) (fun j _ ↦ Nat.zero_le _) (mem_univ i)
  have hcoord : c i ≤ w i * c i := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (hw i))
  omega

/-- Tuple weighted sum agrees with `Finsupp.weight` under the canonical equivalence on a finite
index type. -/
theorem weightedSum_equivFunOnFinite {σ : Type*} [Fintype σ]
    (w : σ → ℕ) (c : σ →₀ ℕ) :
    (∑ i, w i * Finsupp.equivFunOnFinite c i) = c.weight w := by
  classical
  rw [Finsupp.weight_eq_sum]
  simp only [Finsupp.equivFunOnFinite_apply, nsmul_eq_mul]
  apply sum_congr rfl
  intro i _
  exact Nat.mul_comm _ _

/-- The executable positive-weight simplex is equivalent to the canonical subtype of bounded
finitely supported exponent vectors. Nonzero weights are necessary: otherwise the latter subtype
can be infinite while the executable coordinate box is finite. -/
noncomputable def natWeightedSimplexFinsuppEquiv {σ : Type*} [Fintype σ] [DecidableEq σ]
    (w : σ → ℕ) (hw : ∀ i, w i ≠ 0) (W : ℕ) :
    {c : σ →₀ ℕ // c.weight w ≤ W} ≃ ↑(natWeightedSimplex w W) :=
  Equiv.subtypeEquiv Finsupp.equivFunOnFinite fun c ↦ by
    rw [mem_natWeightedSimplex hw, weightedSum_equivFunOnFinite]

/-- The executable positive-weight shell is equivalent to the canonical subtype of exact-weight
finitely supported exponent vectors. -/
noncomputable def natWeightedSimplexShellFinsuppEquiv
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (w : σ → ℕ) (hw : ∀ i, w i ≠ 0) (W : ℕ) :
    {c : σ →₀ ℕ // c.weight w = W} ≃ ↑(natWeightedSimplexShell w W) :=
  Equiv.subtypeEquiv Finsupp.equivFunOnFinite fun c ↦ by
    rw [mem_natWeightedSimplexShell hw, weightedSum_equivFunOnFinite]

/-- The cardinality of bounded positive-weight `Finsupp` exponents is the executable simplex
count. -/
theorem card_finsupp_weight_le_eq_card_natWeightedSimplex
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (w : σ → ℕ) (hw : ∀ i, w i ≠ 0) (W : ℕ) :
    Nat.card {c : σ →₀ ℕ // c.weight w ≤ W} = (natWeightedSimplex w W).card := by
  classical
  calc
    Nat.card {c : σ →₀ ℕ // c.weight w ≤ W} =
        Nat.card ↑(natWeightedSimplex w W) :=
      Nat.card_congr (natWeightedSimplexFinsuppEquiv w hw W)
    _ = Fintype.card ↑(natWeightedSimplex w W) := Nat.card_eq_fintype_card
    _ = (natWeightedSimplex w W).card := Fintype.card_coe _

/-- The cardinality of exact positive-weight `Finsupp` exponents is the executable shell count. -/
theorem card_finsupp_weight_eq_card_natWeightedSimplexShell
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (w : σ → ℕ) (hw : ∀ i, w i ≠ 0) (W : ℕ) :
    Nat.card {c : σ →₀ ℕ // c.weight w = W} = (natWeightedSimplexShell w W).card := by
  classical
  calc
    Nat.card {c : σ →₀ ℕ // c.weight w = W} =
        Nat.card ↑(natWeightedSimplexShell w W) :=
      Nat.card_congr (natWeightedSimplexShellFinsuppEquiv w hw W)
    _ = Fintype.card ↑(natWeightedSimplexShell w W) := Nat.card_eq_fintype_card
    _ = (natWeightedSimplexShell w W).card := Fintype.card_coe _

/-- A positive-weight simplex is the disjoint union of its exact-weight shells from `0` through
`W`, at the level of cardinalities. -/
theorem card_natWeightedSimplex_eq_sum_card_shell
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (w : σ → ℕ) (hw : ∀ i, w i ≠ 0) (W : ℕ) :
    (natWeightedSimplex w W).card =
      ∑ t ∈ range (W + 1), (natWeightedSimplexShell w t).card := by
  classical
  let weight : (σ → ℕ) → ℕ := fun c ↦ ∑ i, w i * c i
  have hmaps : (natWeightedSimplex w W : Set (σ → ℕ)).MapsTo
      weight (range (W + 1) : Set ℕ) := by
    intro c hc
    exact mem_range.mpr (Nat.lt_succ_of_le (weightedSum_le_of_mem_natWeightedSimplex hc))
  rw [card_eq_sum_card_fiberwise (f := weight) hmaps]
  apply sum_congr rfl
  intro t ht
  congr 1
  ext c
  simp only [mem_filter, mem_natWeightedSimplex hw, mem_natWeightedSimplexShell hw]
  constructor
  · exact fun h ↦ h.2
  · intro hc
    have htW : t ≤ W := Nat.le_of_lt_succ (mem_range.mp ht)
    exact ⟨hc.le.trans htW, hc⟩

private def ordinarySimplex (σ : Type*) [Fintype σ] (W : ℕ) :=
  {c : σ → ℕ // ∑ i, c i ≤ W}

private def exactSimplex (σ : Type*) [Fintype σ] (W : ℕ) :=
  {c : Option σ → ℕ // ∑ i, c i = W}

/-- Slack-coordinate equivalence between the unit-weight executable simplex and functions on
`Option σ` whose coordinates sum exactly to `W`. The `none` coordinate stores the unused budget.
This is the public exact-simplex form of stars and bars. -/
def natWeightedSimplexOneEquivExact
    {σ : Type*} [Fintype σ] [DecidableEq σ] (W : ℕ) :
    ↑(natWeightedSimplex (fun _ : σ ↦ 1) W) ≃
      {c : Option σ → ℕ // ∑ i, c i = W} :=
  {
    toFun := fun c ↦ ⟨fun i ↦ i.elim (W - ∑ j, c.1 j) c.1, by
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some]
      exact Nat.sub_add_cancel <| by
        simpa only [one_mul] using weightedSum_le_of_mem_natWeightedSimplex c.2⟩
    invFun := fun c ↦ ⟨fun i ↦ c.1 (some i), by
      apply (mem_natWeightedSimplex (fun _ ↦ one_ne_zero)).mpr
      simpa only [one_mul] using show (∑ i, c.1 (some i)) ≤ W by
        have hc := c.2
        rw [Fintype.sum_option] at hc
        change c.1 none + (∑ i, c.1 (some i)) = W at hc
        omega⟩
    left_inv := fun c ↦ by
      apply Subtype.ext
      funext i
      rfl
    right_inv := fun c ↦ by
      apply Subtype.ext
      funext i
      cases i with
      | none =>
          have hc := c.2
          rw [Fintype.sum_option] at hc
          change W - (∑ j, c.1 (some j)) = c.1 none
          omega
      | some i => rfl
  }

/-- The unit-weight executable simplex is the subtype of tuples of total at most `W`. -/
private def natWeightedSimplexOneEquivOrdinary {σ : Type*} [Fintype σ] [DecidableEq σ]
    (W : ℕ) : ↑(natWeightedSimplex (fun _ : σ ↦ 1) W) ≃ ordinarySimplex σ W where
  toFun c := ⟨c.1, by
    simpa only [one_mul] using weightedSum_le_of_mem_natWeightedSimplex c.2⟩
  invFun c := ⟨c.1, (mem_natWeightedSimplex (fun _ ↦ one_ne_zero)).mpr
    (by simpa only [one_mul] using c.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def ordinaryEquivExact {σ : Type*} [Fintype σ] (W : ℕ) :
    ordinarySimplex σ W ≃ exactSimplex σ W := by
  classical
  exact (natWeightedSimplexOneEquivOrdinary W).symm.trans (natWeightedSimplexOneEquivExact W)

private noncomputable def ordinaryEquivSym {σ : Type*} [Fintype σ] (W : ℕ) :
    ordinarySimplex σ W ≃ Sym (Option σ) W := by
  classical
  exact (ordinaryEquivExact W).trans (Sym.equivNatSumOfFintype _ _).symm

private noncomputable instance ordinarySimplexFintype {σ : Type*} [Fintype σ] (W : ℕ) :
    Fintype (ordinarySimplex σ W) := by
  classical
  exact Fintype.ofEquiv (Sym (Option σ) W) (ordinaryEquivSym W).symm

private theorem card_ordinarySimplex {σ : Type*} [Fintype σ] (W : ℕ) :
    Fintype.card (ordinarySimplex σ W) =
      (W + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  rw [Fintype.card_congr (ordinaryEquivSym W), Sym.card_sym_eq_choose,
    Fintype.card_option]
  have hbase : Fintype.card σ + 1 + W - 1 = W + Fintype.card σ := by omega
  rw [hbase]
  exact Nat.choose_symm_add

private theorem card_natWeightedSimplex_one_aux {σ : Type*} [Fintype σ] [DecidableEq σ]
    (W : ℕ) :
    (natWeightedSimplex (fun _ : σ ↦ 1) W).card =
      Fintype.card (ordinarySimplex σ W) := by
  rw [← Fintype.card_coe]
  exact Fintype.card_congr (natWeightedSimplexOneEquivOrdinary W)

/-- Bounded stars and bars: with unit weights, the box counts precisely the tuples of total
degree at most `W`. At an empty index type this equals one, also for `W = 0`. -/
theorem card_natWeightedSimplex_one {σ : Type*} [Fintype σ] [DecidableEq σ]
    (W : ℕ) :
    (natWeightedSimplex (fun _ : σ ↦ 1) W).card =
      (W + Fintype.card σ).choose (Fintype.card σ) := by
  rw [card_natWeightedSimplex_one_aux, card_ordinarySimplex]

end Finset

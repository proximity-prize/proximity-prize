import ProximityPrize.SubmissionLower.CramerRank
import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1400000
noncomputable section
namespace Koala29.Cramer
open Finset
open scoped Classical
/-- Rank of the original affine equations together with the selected hit rows. -/
def rowRank (F : Type*) [Field F] {α κ ι V : Type*} [AddCommGroup V] [Module F V]
    (original : α → κ → V) (hitRow : ι → V) (S : Finset ι) (z : α) : ℕ :=
  Module.finrank F (Submodule.span F (Set.range (original z) ∪ hitRow '' (S : Set ι)))

section
variable {F α κ ι V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [AddCommGroup W] [Module F W] {I : Finset ι} {U : Finset α}
  {e : ℕ} {hit : α → ι → Prop}
variable (original : α → κ → V) (hitRow : ι → V)

private def rowSpace (F : Type*) [Field F] [Module F V] (original : α → κ → V)
    (hitRow : ι → V) (S : Finset ι) (z : α) : Submodule F V :=
  Submodule.span F (Set.range (original z) ∪ hitRow '' (S : Set ι))

theorem rowRank_empty (F : Type*) [Field F] [Module F V] (z : α) :
    rowRank F original hitRow ∅ z =
    Module.finrank F (Submodule.span F (Set.range (original z))) := by
  have he : ((∅ : Finset ι) : Set ι) = ∅ := by ext; simp
  rw [rowRank,he,Set.image_empty,Set.union_empty]

private theorem rowRank_insert (F : Type*) [Field F] [Module F V] [FiniteDimensional F V]
    (S : Finset ι) (i : ι) (z : α) :
    rowRank F original hitRow (insert i S) z =
      if hitRow i ∈ rowSpace F original hitRow S z then rowRank F original hitRow S z
      else rowRank F original hitRow S z + 1 := by
  change Module.finrank F (rowSpace F original hitRow (insert i S) z) = _
  have he : rowSpace F original hitRow (insert i S) z =
      rowSpace F original hitRow S z ⊔ Submodule.span F {hitRow i} := by
    unfold rowSpace
    rw [coe_insert,Set.image_insert_eq,Set.union_insert,Submodule.span_insert,sup_comm]
  rw [he]
  split
  · next h => rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h)]; rfl
  · next h => exact Submodule.finrank_sup_span_singleton h

private theorem rowRank_flat (F : Type*) [Field F] [Module F V] [FiniteDimensional F V]
    (S : Finset ι) (i : ι) (z : α) :
    rowRank F original hitRow (insert i S) z = rowRank F original hitRow S z ↔
      hitRow i ∈ rowSpace F original hitRow S z := by
  rw [rowRank_insert]
  split <;> simp_all

/-- A nonzero solution functional annihilates every selected row. -/
theorem row_rule (test : α → V →ₗ[F] W) (hne : ∀ z ∈ U, test z ≠ 0)
    (horig : ∀ z ∈ U, ∀ r, test z (original z r) = 0)
    (hiff : ∀ z ∈ U, ∀ i ∈ I, hit z i ↔ test z (hitRow i) = 0)
    (hu : ∀ S ⊆ I, ∀ G ⊆ U, (∀ z ∈ G, ∀ i ∈ S, hit z i) →
      1 < G.card → S.card ≤ 132300)
    (hm : ∀ S ⊆ I, S.card ≤ 132301 → ∀ z ∈ U, ∀ B ⊆ U,
      (∀ x ∈ B, rowRank F original hitRow S x < rowRank F original hitRow S z) →
      B.card ≤ (132302-S.card)*e) :
    Rule hit I e (Module.finrank F V) (rowRank F original hitRow) U := by
  have hker : ∀ S ⊆ I, ∀ z ∈ U, (∀ i ∈ S, hit z i) →
      rowSpace F original hitRow S z ≤ LinearMap.ker (test z) := by
    intro S hS z hz hh
    apply Submodule.span_le.mpr
    rintro _ (⟨r,rfl⟩ | ⟨i,hi,rfl⟩)
    · exact horig z hz r
    · exact (hiff z hz i (hS hi)).mp (hh i hi)
  refine ⟨?_,?_,?_,?_,hu,hm⟩
  · intro S i z
    rw [rowRank_insert]
    split <;> omega
  · intro S T i z hST heq
    apply (rowRank_flat ..).mpr
    have hle : rowSpace F original hitRow S z ≤ rowSpace F original hitRow T z :=
      Submodule.span_mono (Set.union_subset_union_right _ (Set.image_mono hST))
    exact hle ((rowRank_flat ..).mp heq)
  · intro S hS z hz hh
    apply Submodule.finrank_lt
    intro he
    apply hne z hz
    apply LinearMap.ker_eq_top.mp
    exact top_unique (he ▸ hker S hS z hz hh)
  · intro S hS z hz hh i hi heq
    apply (hiff z hz i hi).mpr
    exact hker S hS z hz hh ((rowRank_flat ..).mp heq)
end

end Koala29.Cramer
end

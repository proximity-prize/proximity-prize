import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

set_option Elab.async false

set_option autoImplicit false

namespace Koala6977.Low.OrderSum
open Finset

/-- An order receipt pays its rank cap up to the next boundary, exclusively. -/
structure Step where
  stop : Nat
  price : Nat
deriving Inhabited

def bill : Nat → List Step → Nat
  | _, [] => 0
  | r, p::rest => (p.stop-r)*p.price + bill p.stop rest

/-- The final stop may exceed the largest order used by the proof. -/
def Valid (rank : Nat → Nat) (last : Nat) : Nat → List Step → Prop
  | r, [] => last ≤ r
  | r, p::ps => r ≤ p.stop ∧ rank r ≤ p.price ∧ Valid rank last p.stop ps

theorem bill_bound {rank : Nat → Nat} (hanti : Antitone rank) {last r : Nat} {xs : List Step}
    (h : Valid rank last r xs) : (∑ i ∈ Ico r last, rank i) ≤ bill r xs := by
  induction xs generalizing r with
  | nil => simp [Valid] at h; simp [bill,Ico_eq_empty_of_le h]
  | cons x xs ih =>
    obtain ⟨hlo,hr,hnext⟩ := h
    rw [bill]
    by_cases hstop : x.stop ≤ last
    · rw [← sum_Ico_consecutive (f:=rank) hlo hstop]
      apply Nat.add_le_add _ (ih hnext)
      calc ∑ i ∈ Ico r x.stop, rank i ≤ ∑ _ ∈ Ico r x.stop, x.price :=
              sum_le_sum fun i hi => (hanti (mem_Ico.mp hi).1).trans hr
        _ = _ := by simp
    · calc ∑ i ∈ Ico r last, rank i ≤ ∑ _ ∈ Ico r last, x.price :=
              sum_le_sum fun i hi => (hanti (mem_Ico.mp hi).1).trans hr
        _ = (last-r)*x.price := by simp
        _ ≤ (x.stop-r)*x.price := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := Nat.le_add_right _ _

/-- A computational witness may depend on the current order. -/
def check {α : Type*} (get : α → Step) (ok : Nat → α → Bool) (last : Nat) :
    Nat → List α → Bool
  | r, [] => last ≤ r
  | r, a::ls => (r ≤ (get a).stop && ok r a) && check get ok last (get a).stop ls

theorem check_sound {α : Type*} {get : α → Step} {ok : Nat → α → Bool}
    {rank : Nat → Nat} (hs : ∀ r a, ok r a = true → rank r ≤ (get a).price)
    {last r : Nat} {xs : List α} (h : check get ok last r xs = true) :
    Valid rank last r (xs.map get) := by
  induction xs generalizing r with
  | nil => simpa [check,Valid] using h
  | cons a xs ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1,hs _ _ h.1.2,ih h.2⟩

end Koala6977.Low.OrderSum

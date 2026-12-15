import ProximityPrize.SubmissionLower.Port79_21Bank
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

namespace Koala6979.Part21
noncomputable section

open Polynomial Finset
open K1 (K I node)
open K1_13 (Geom Row embed extend jet atJet shiftJet OrderAt)
open K1_13_2 (SourceExponent Local topWeight toRow)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Row4Bank24000
open scoped BigOperators
section Source

open PolynomialDifferential ReedSolomon.HiddenDerivative


-- The abstract sum comparison is from Jet4_PrimaryRow4_24000 at 26c6d07.
private theorem sum_three_part_le {α : Type*} [Fintype α]
    (f f1 f2 f3 : α → ℕ) (A B C D : ℕ)
    (hpt : ∀ i, f i = f1 i + f2 i + f3 i)
    (h1 : (∑ i : α, f1 i) ≤ A) (h2 : (∑ i : α, f2 i) ≤ B) (h3 : (∑ i : α, f3 i) ≤ C)
    (hsum : A + B + C ≤ D) :
    (∑ i : α, f i) ≤ D := by
  have heq : (∑ i : α, f i) = (∑ i : α, f1 i) + (∑ i : α, f2 i) + (∑ i : α, f3 i) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => hpt i
  rw [heq]
  exact (Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans hsum

theorem total_debit : (∑ i : BlockIndex24000, debit24000 i) ≤ 12789726637013841935 := by
  refine sum_three_part_le debit24000 _ _ _ _ _ _ _ (fun i => ?_)
    Rem.head_sum_le24000 Plateau.plateau_sum_le24000 Rem.tail_sum_le24000 (by decide)
  by_cases h1 : i.1.val < 13920
  · have h2 : ¬ plateau24000 i := by unfold plateau24000; omega
    have h3 : ¬ (28800 ≤ i.1.val) := by omega
    simp only [h1, h2, h3, ite_true, ite_false, add_zero]
  · by_cases h2 : i.1.val < 28800
    · have hp : plateau24000 i := by unfold plateau24000; omega
      have h3 : ¬ (28800 ≤ i.1.val) := by omega
      simp only [h1, hp, h3, ite_true, ite_false, zero_add, add_zero]
    · have hp : ¬ plateau24000 i := by unfold plateau24000; omega
      have h3 : 28800 ≤ i.1.val := by omega
      simp only [h1, hp, h3, ite_true, ite_false, zero_add]

#print axioms total_debit
end Source
end
end Koala6979.Part21

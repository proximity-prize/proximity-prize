import ProximityPrize.SubmissionLower.Layer6971PoleBankRank
import Mathlib.Algebra.BigOperators.Intervals

set_option Elab.async false
namespace Koala6971.TrimBank
open Finset K1_13 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_1
open scoped BigOperators
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

def tri (n : ℕ) := n*(n-1)/2
def affine (n a d : ℕ) := n*a - d*tri n

private theorem affine_eq (n a d : ℕ) (h : ∀ i<n, d*i≤a) :
    ∑ i ∈ range n, (a-d*i) = affine n a d := by
  have eq : (∑ i ∈ range n, (a-d*i)) + d*(∑ i ∈ range n, i) = n*a := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    calc
      _ = ∑ _i ∈ range n, a := Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (h i (mem_range.mp hi))
      _ = n*a := by simp
  rw [Finset.sum_range_id] at eq
  unfold affine tri
  omega

def count (J T q : ℕ) : ℕ :=
  let n := min q (min T (J/2))+1
  let l := min n (J+1-q)
  affine l (q+1) 1 + affine (n-l) (J+1-2*l) 2

theorem grade_count (a : Shape) (q : ℕ) : gradeCount a q=count a.j a.t q := by
  let n := min q (min a.t (a.j/2))+1
  let l := min n (a.j+1-q)
  have hl : l≤n := min_le_left .. 
  have hq : ∀ i<n, i≤q ∧ 2*i≤a.j := by
    intro i hi; dsimp [n] at hi; omega
  change (∑ k ∈ range n, (min (q-k) (a.j-2*k)+1))=_
  rw [show n=l+(n-l) by omega,Finset.sum_range_add]
  change _=affine l (q+1) 1 + affine (n-l) (a.j+1-2*l) 2
  congr 1
  · rw [←affine_eq _ _ _ (by intro i hi; have := hq i (hi.trans_le hl); omega)]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have h := hq i (hi'.trans_le hl)
    dsimp [l] at hi'
    omega
  · rw [←affine_eq _ _ _ (by intro i hi; have := hq (l+i) (by omega); omega)]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have hh := hq (l+i) (by omega)
    have hm : l=n ∨ l=a.j+1-q := by dsimp [l]; omega
    omega

private theorem slot_card (a : Shape) (q : ℕ) : Fintype.card (Slot a q)=gradeCount a q := by
  simp only [Fintype.card_sigma,Fintype.card_fin,gradeCount]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => min (q-k) (a.j-2*k)+1)]

def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumN f n + f n

theorem sumN_eq (f : ℕ → ℕ) (n : ℕ) : sumN f n=∑ i∈range n, f i := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,Finset.sum_range_succ,ih]

theorem sumN_add (f : ℕ → ℕ) (m n : ℕ) :
    sumN f (m+n)=sumN f m+sumN (fun i=>f (m+i)) n := by
  simp only [sumN_eq,Finset.sum_range_add]

def actualDebit (a : Shape) (u C : ℕ) : ℕ :=
  sumN (fun q => (Koala6971.PolePower.gradeLength a.b a.j u q-q)*count a.j a.t q*(C+1+(a.b-q))) (a.b+1)

theorem simple_debit_eq (a : Shape) (u C : ℕ) :
    Koala6971.PoleRanks.testDebit a C (fun q => SmallerTests a u q.val)=actualDebit a u C := by
  unfold Koala6971.PoleRanks.testDebit actualDebit
  rw [sumN_eq]
  simp only [SmallerTests,Fintype.card_prod,Fintype.card_fin,slot_card,grade_count]
  exact Fin.sum_univ_eq_sum_range (fun q : ℕ =>
    (Koala6971.PolePower.gradeLength a.b a.j u q-q)*count a.j a.t q*(C+1+(a.b-q))) (a.b+1)

end Koala6971.TrimBank
#print axioms Koala6971.TrimBank.simple_debit_eq

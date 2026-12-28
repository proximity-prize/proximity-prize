import ProximityPrize.SubmissionLower.HingeStack
import ProximityPrize.SubmissionLower.CroppedDifference
set_option Elab.async false

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1600000
namespace Aster71.Hinge
open Finset
variable {a w p P R b m k v r t j u δ : ℕ}

theorem odd_tail (hR : 0<R) (hv : m+P+R≤a+v) :
    tail a m P R ≤ tail a m P (R-1) + (R+1)*triangle (v-1) := by
  unfold tail
  rw [sum_range_succ']
  rw [Nat.sub_zero,show R-1+1=R by omega]
  refine Nat.add_le_add (sum_le_sum fun i hi => ?_) ?_
  · rw [show R-(i+1)=R-1-i by omega]
  unfold tailLoss
  rw [show (R+1)*triangle (v-1) = ∑ _ ∈ range (R+1), triangle (v-1) by rw [sum_const,card_range,smul_eq_mul]]
  exact sum_le_sum fun i _ => (loss_mono _ (by omega : m+P+R-(a+2*i)≤v)).trans (budget_loss ..)

def spare (w p : ℕ) := 2*tri (w/2-p)
theorem odd_correction (hw : w%2=1) (hp : 2*p≤w) :
    correction a w p m ≤ correction a (w-1) p m +
      spare w p * triangle (peak a w p m-1) := by
  rw [correction,correction,spare,tri_eq,triangle,show (w-1)/2=w/2 by omega,
    mul_sum,sum_mul,←sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  rw [show w-1-2*(p+1+i)=w-2*(p+1+i)-1 by omega,
      show 2*(w/2-p-i)=w-2*(p+1+i)+1 by omega]
  exact odd_tail (by omega) (by unfold peak;omega)

def budgetPair (a w p m b u r j : ℕ) :=
  if u=6 then budgetTail a w p m b r j else
    budgetTail a (w-1) p m b r j + spare w p * tri (peak a w p m-1)

theorem pair_correction (hp : 3≤p) (hw : 2*(p+1)+1≤w) (hb : b≤a) (hj : j≤m)
    (hu : u=6 ∨ u=7 ∧ w%2=1) (hr : r=2 ∨ r=3) :
    correction a w p m ≤ correction (a-b) (w-u) (p-r) (m-j) + budgetPair a w p m b u r j := by
  unfold budgetPair
  rcases hu with rfl|⟨rfl,ho⟩
  · rw [if_pos rfl]
    exact both hp (by omega) hb hj hr
  rw [if_neg (by decide : ¬ (7:ℕ)=6),tri_eq,←Nat.add_assoc,show w-7=w-1-6 by omega]
  exact (odd_correction ho (by omega)).trans
    (Nat.add_le_add_right (both hp (by omega) hb hj hr) _)

def pairFee (a w k m b u t j : ℕ) :=
  Trim.changeFee (w-3*(k+1)) (w-u-3*(k-t+1)) (Trim.arg w m a k)
    (Trim.arg (w-u) (m-j) (a-b) (k-t))

def pairApproved (a w k p b u t r m δ j : ℕ) : Bool :=
  allowed a w k p m && allowed (a-b) (w-u) (k-t) (p-r) (m-j) &&
    decide (b≤a ∧ j≤m ∧ w-u-3*(k-t+1)≤w-3*(k+1) ∧ 3≤p ∧ 2*(p+1)+1≤w ∧
      (u=6 ∨ u=7 ∧ w%2=1) ∧ (r=2 ∨ r=3) ∧
      value a w k p m + 12*(pairFee a w k m b u t j + budgetPair a w p m b u r j : ℕ) ≤
      12*(δ:ℤ) + value (a-b) (w-u) (k-t) (p-r) (m-j))

theorem pairApproved_le (h : pairApproved a w k p b u t r m δ j=true) :
    bill a w k p m ≤ δ + bill (a-b) (w-u) (k-t) (p-r) (m-j) := by
  simp only [pairApproved,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨h₁,h₂⟩,hb,hj,hk,hp,hw,hu,hr,hg⟩ := h
  have x := bill_value (allowed_scope h₁)
  have y := bill_value (allowed_scope h₂)
  have he := pair_correction hp hw hb hj hu hr
  have hf : Trim.errorFix (a-b) (w-u) (k-t) (m-j) ≤ Trim.errorFix a w k m + pairFee a w k m b u t j := by
    unfold Trim.errorFix pairFee
    exact Trim.change_bound hk (Nat.sub_le k t)
  omega
end Aster71.Hinge

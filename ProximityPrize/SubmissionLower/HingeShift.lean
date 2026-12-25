import ProximityPrize.SubmissionLower.HingeFast
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Aster71.Hinge
open Finset
variable {a w p n m k P R v r j b t x z : ℕ}

theorem tail_mono {f g : ℕ → ℕ → ℕ} (C : ℕ)
    (h : ∀ d t, d≤R → t≤R-d → f d t ≤ g d t + C) :
    (∑ d ∈ range (R+1),∑ t ∈ range (R-d+1), f d t) ≤
      (∑ d ∈ range (R+1),∑ t ∈ range (R-d+1),g d t) + triangle (R+1)*C := by
  rw [triangle,sum_mul,←sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  rw [mem_range] at hd
  have he : (R+1-d)*C=∑ _ ∈ range (R-d+1), C := by
    rw [sum_const,card_range,smul_eq_mul,show R+1-d=R-d+1 by omega]
  rw [he,←sum_add_distrib]
  exact sum_le_sum fun t ht => h d t (by omega) (Nat.le_of_lt_succ (mem_range.mp ht))

theorem tail_max (hv : m+P+R≤a+v) :
    tail a m P R ≤ triangle (R+1)*triangle (v-1) := by
  have h : tail a m P R ≤ (∑ d ∈ range (R+1), ∑ _t ∈ range (R-d+1),(0:ℕ)) +
      triangle (R+1)*triangle (v-1) := by
    unfold tail tailLoss
    refine tail_mono _ fun d t _ _ => ?_
    rw [zero_add]
    exact (loss_mono _ (by omega : m+P+(R-d)-(a+2*t) ≤ v)).trans (budget_loss ..)
  simpa only [sum_const_zero,zero_add] using h

theorem tail_shift (hv : m+P+R≤a+v) (hp : 3≤P) (hb : b≤a) (hj : j≤m) :
    tail a m P R ≤ tail (a-b) (m-j) (P-3) R + triangle (R+1)*(v*(j+3-b)) := by
  unfold tail tailLoss
  refine tail_mono _ fun d t _ _ => ?_
  refine (loss_lip _ _ _).trans (Nat.add_le_add_left ?_ _)
  exact Nat.mul_le_mul (by omega) (by omega)

def peak (a w p m : ℕ) := m+w-(a+p+1)

theorem three_shift (hp : 3≤p) (hw : 2*p≤w) (hb : b≤a) (hj : j≤m) :
    correction a w p m ≤ correction (a-b) (w-6) (p-3) (m-j) +
      tower w p * (peak a w p m*(j+3-b)) := by
  rw [correction,correction,tower,show (w-6)/2-(p-3)=w/2-p by omega,sum_mul,
    ←sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  rw [show w-6-2*(p-3+1+i)=w-2*(p+1+i) by omega,
    show p-3+1+i=p+1+i-3 by omega]
  exact tail_shift (by unfold peak;omega) (by omega) hb hj

theorem two_shift (hp : 2≤p) (hw : 2*(p+1)≤w) (hb : b≤a) (hj : j≤m) :
    correction a w p m ≤ correction (a-b) (w-6) (p-2) (m-j) +
      tower w p * (peak a w p m*(j+3-b)) +
      triangle (w-2*(p+1)+1) * triangle (peak a w p m-1) := by
  have h := three_shift (p:=p+1) (by omega) hw hb hj
  rw [show p+1-3=p-2 by omega] at h
  have h₁ : correction a w p m = correction a w (p+1) m + tail a m (p+1) (w-2*(p+1)) := by
    unfold correction
    rw [show w/2-p=w/2-(p+1)+1 by omega,sum_range_succ']
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1, Nat.add_left_comm 1]
  have h₂ : tower w (p+1)≤tower w p := by
    unfold tower
    rw [show w/2-p=w/2-(p+1)+1 by omega,sum_range_succ']
    refine le_trans ?_ (Nat.le_add_right _ _)
    refine sum_le_sum fun i _ => ?_
    rw [show p+1+(i+1)=p+1+1+i by omega]
  rw [h₁]
  refine Nat.add_le_add (h.trans (Nat.add_le_add_left ?_ _)) (tail_max (by unfold peak;omega))
  exact Nat.mul_le_mul h₂ (Nat.mul_le_mul_right _ (by unfold peak;omega))

end Aster71.Hinge

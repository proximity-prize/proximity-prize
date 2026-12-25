import ProximityPrize.SubmissionLower.HingeLayer
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Aster71.Hinge
open Finset

variable {a m P C R d t v w s i j k n : ℕ}

def drop (s i : ℕ) := max ((3*i+1)/2) (2*i-s)
def pulse (s v i : ℕ) : ℕ := (v-i)-(v-drop s i)
def loss (s v : ℕ) : ℕ := ∑ i ∈ range v,pulse s v (i+1)

theorem pulse_add (s v i : ℕ) : pulse s v i + (v-drop s i) = v-i := by
  unfold pulse drop
  omega

theorem pulse_mono (s i : ℕ) (h : w≤v) : pulse s w i ≤ pulse s v i := by
  unfold pulse drop
  omega

theorem extend (s v n : ℕ) (h : v≤n) :
    (∑ i ∈ range n,pulse s v (i+1)) = loss s v := by
  unfold loss
  symm
  refine sum_subset (range_mono h) ?_
  intro i _ hi
  simp only [mem_range] at hi
  unfold pulse
  omega

theorem loss_mono (s : ℕ) (h : w≤v) : loss s w ≤ loss s v := by
  rw [←extend s w v h,loss]
  exact sum_le_sum fun i _ => pulse_mono _ _ h

theorem loss_lip (s v w : ℕ) : loss s v ≤ loss s w + v*(v-w) := by
  by_cases hv : v≤w
  · exact (loss_mono s hv).trans (Nat.le_add_right _ _)
  rw [←extend s w v (by omega),loss]
  have h : v*(v-w) = ∑ _i ∈ range v,(v-w) := by simp
  rw [h,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold pulse drop
  omega

def triangle (v : ℕ) := ∑ i ∈ range v, (v-i)

theorem triangle_twice (v : ℕ) : 2 * triangle v = v*(v+1) := by
  induction v with
  | zero => simp [triangle]
  | succ v ih =>
    have h : triangle (v+1) = triangle v + (v+1) := by
      unfold triangle
      rw [sum_range_succ',Nat.add_comm _ (v+1-0),Nat.sub_zero,Nat.add_comm (v+1)]
      simp
    rw [h,Nat.mul_add,ih]
    ring

theorem budget_loss (s v : ℕ) : loss s v ≤ triangle (v-1) := by
  have h : (∑ i ∈ range v,(v-(i+1))) = triangle (v-1) := by
    cases v with
    | zero => simp [triangle]
    | succ v => rw [sum_range_succ];simp [triangle]
  rw [←h,loss]
  refine sum_le_sum fun i _ => ?_
  exact Nat.sub_le _ _

theorem loss_split (s v n : ℕ) (hn : v+s≤2*(n+1)) :
    loss s v + ∑ i ∈ range n,(v-drop s (i+1)) = triangle (v-1) := by
  have hh : (∑ i ∈ range n,(v-drop s (i+1))) =
      ∑ i ∈ range v,(v-drop s (i+1)) := by
    by_cases h : n ≤ v
    · refine sum_subset (range_mono h) ?_
      intro i _ hi
      simp only [mem_range] at hi
      unfold drop
      omega
    symm
    refine sum_subset (range_mono (show v≤n by omega)) ?_
    intro i _ hi
    simp only [mem_range] at hi
    unfold drop
    omega
  rw [hh,loss,←sum_add_distrib]
  simp only [pulse_add]
  cases v with
  | zero => simp [triangle]
  | succ v => rw [sum_range_succ];simp [triangle]

def gross (m R t x : ℕ) :=
  min (m+1+R-(3*(x+2*t)+1)/2) (m+1+2*R-2*(x+2*t))

theorem edge_adjust (ht : t≤R) (ha : P+t ≤ a) (x : ℕ) :
    payout a m P R x t + (m+P+R-(a+2*t)-drop (R-t) x) =
      gross m R t x := by
  unfold payout drop gross
  omega

theorem row_adjust (ht : t≤R) (ha : P+t ≤ a)
    (hn : m+P+R-(a+2*t)+(R-t)≤2*(C+R-t+1)) :
    (∑ i ∈ range (C+R-t),payout a m P R (i+1) t)
        + triangle (m+P+R-(a+2*t)-1) =
      (∑ i ∈ range (C+R-t),gross m R t (i+1)) + loss (R-t) (m+P+R-(a+2*t)) := by
  rw [←loss_split (R-t) (m+P+R-(a+2*t)) _ hn, Nat.add_comm (loss _ _),
    ←Nat.add_assoc,←sum_add_distrib]
  simp only [edge_adjust ht ha]

end Aster71.Hinge

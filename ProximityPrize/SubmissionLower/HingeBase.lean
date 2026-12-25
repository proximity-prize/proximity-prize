import ProximityPrize.SubmissionLower.HingePulse
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Aster71.Hinge
open Finset
variable {a m C R E d f B J i j t b n v P : ℕ}

theorem sum_triangle (m n : ℕ) :
    (∑ i ∈ range n, (m-i)) + triangle (m-n) = triangle m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.add_assoc,←Nat.sub_sub]
    have h (x : ℕ) : x + triangle (x-1) = triangle x := by
      cases x with
      | zero => simp
      | succ x =>
        unfold triangle
        rw [Nat.succ_sub_one,sum_range_succ' (n:=x)]
        simp [Nat.add_comm]
    rw [h,ih]

theorem fixed_row (hm : 2*t≤m) (ht : t≤n) :
    (∑ i ∈ range (n+1),(m-i-min i t)) + triangle (m-t-(n+1)) =
      triangle (m-t) + triangle t := by
  have h : (∑ i ∈ range (n+1),(m-i-min i t)) =
      ∑ i ∈ range (n+1),(m-t-i+(t-i)) := by
    exact sum_congr rfl fun i _ => by omega
  have hx := sum_triangle t (n+1)
  rw [show t-(n+1)=0 by omega,show triangle 0=0 by simp [triangle],Nat.add_zero] at hx
  rw [h,sum_add_distrib,hx,add_right_comm,sum_triangle]

theorem origin_active (hb : b ≤ R) :
    active C R E 0 0 b i = min i (R-b) := by
  simp only [active,Nat.mul_zero,Nat.add_zero,Nat.zero_div,Nat.min_zero,
    Nat.sub_zero]
  omega

def head (a m P R t : ℕ) :=
  ∑ i ∈ range (a-(R-t)-P+1),(m-i-min i t)

theorem origin_total (a m C R E d : ℕ) :
    slice a m C R E d 0 0 = ∑ t ∈ range (R+1),head a m (C+d) R t := by
  simp only [slice,Nat.mul_zero,Nat.add_zero,Nat.sub_zero]
  refine sum_nbij' (fun b => R-b) (fun t => R-t) ?_ ?_ ?_ ?_ ?_
  · intro b _
    rw [mem_range];omega
  · intro t _
    rw [mem_range];omega
  · intro b hb
    rw [mem_range] at hb;omega
  · intro t ht
    rw [mem_range] at ht;omega
  · intro b hb
    rw [mem_range] at hb
    unfold head
    rw [show R-(R-b)=b by omega,←Nat.sub_sub]
    refine sum_congr rfl fun i _ => ?_
    rw [origin_active (by omega : b ≤ R)]

theorem first_row (ht : t≤R) (ha : R+P≤a) (hm : 2*R≤m) :
    head a m P R t + triangle (m+P+R-(a+2*t)-1) = triangle (m-t)+triangle t := by
  have h : m+P+R-(a+2*t)-1=m-t-(a-(R-t)-P+1) := by omega
  rw [h,head]
  exact fixed_row (by omega) (by omega)

def countAt (a m C R d : ℕ) :=
  ∑ t ∈ range (R+1), ∑ i ∈ range (C+R-t), payout a m (C+d) R (i+1) t

def unsigned (m C R : ℕ) :=
  ∑ t ∈ range (R+1), ∑ i ∈ range (C+R-t), gross m R t (i+1)

def whole (m R : ℕ) := ∑ t ∈ range (R+1), (triangle (m-t)+triangle t)

def tailLoss (a m P R : ℕ) := ∑ t ∈ range (R+1), loss (R-t) (m+P+R-(a+2*t))

theorem low_change (hC : 2 ≤ C) (hr : R≤E) (he : E≤C)
    (ha : 2*(2*C+R+3*d) ≤ a) (hm : 3*(2*C+R+3*d) ≤ 2*m)
    (h₀ : m+d≤a+C) :
    total a m C R E d + unsigned m C R + tailLoss a m (C+d) R =
      total a m (C-1) (R+2) E d + whole m R := by
  have h := total_step hC hr he ha hm
  rw [before_formula hr he,origin_total] at h
  let O := fun t => triangle (m+(C+d)+R-(a+2*t)-1)
  have h₁ : countAt a m C R d + (∑ t ∈ range (R+1),O t) =
      unsigned m C R + tailLoss a m (C+d) R := by
    unfold countAt unsigned tailLoss O
    rw [←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    exact row_adjust (by omega) (by omega) (by omega)
  have h₂ : (∑ t ∈ range (R+1),head a m (C+d) R t) + (∑ t ∈ range (R+1),O t) =
      whole m R := by
    rw [←sum_add_distrib,whole]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    exact first_row (by omega) (by omega) (by omega)
  unfold countAt at h₁
  rw [Nat.add_assoc,←h₁,←Nat.add_assoc,h,Nat.add_assoc,h₂]
end Aster71.Hinge

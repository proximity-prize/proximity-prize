import ProximityPrize.SubmissionLower.HingePay
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Aster71.Hinge
open Finset
variable {a w p m k P R C d t n : ℕ}

def units (a m P b : ℕ) :=
  ∑ i ∈ range (a-b-P+1), (m-(i+b+P))

def ridge (a m P R : ℕ) :=
  ∑ b ∈ range (R+1),units a m P b

theorem ridge_eq (a m P R : ℕ) :
    ridge a m P R = ∑ t ∈ range (R+1),units a m P (R-t) := by
  unfold ridge
  refine sum_nbij' (fun b => R-b) (fun t => R-t) ?_ ?_ ?_ ?_ ?_
  · intro b _;rw [mem_range];omega
  · intro t _;rw [mem_range];omega
  · intro b hb;rw [mem_range] at hb;omega
  · intro t ht;rw [mem_range] at ht;omega
  · intro b hb;rw [mem_range] at hb;rw [show R-(R-b)=b by omega]

theorem high_head (hp : R≤P) (ha : P+2*R≤a) (hm : a+2*R≤m) (ht : t≤R) :
    head a m P R t = units a m P (R-t) +
      (a-(R-t)-P+1)*(P+R-2*t) + triangle t := by
  have hz : 2*t≤P+R := by omega
  have h₁ := sum_triangle t (a-(R-t)-P+1)
  rw [show t-(a-(R-t)-P+1)=0 by omega, show triangle 0=0 by simp [triangle],Nat.add_zero] at h₁
  rw [←h₁]
  have h₂ : (a-(R-t)-P+1)*(P+R-2*t) =
      ∑ _i ∈ range (a-(R-t)-P+1),(P+R-2*t) := by simp
  rw [h₂,head,units,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi;omega

def spread (a P R d t : ℤ) :=
  2*(a+1-P-R+t)*(P+R-2*t)+t*(t+1)-2*(P-d+R-t)*(a+1-P-t)

theorem high_row (hc : R≤C) (ha : 2*(2*C+R+3*d)≤a)
    (hm : a+2*(2*C+R+3*d)≤m) (ht : t≤R) :
    2*((head a m (C+d) R t:ℤ) - units a m (C+d) (R-t) -
      (∑ i ∈ range (C+R-t), payout a m (C+d) R (i+1) t : ℕ)) =
      spread a (C+d:ℕ) R d t := by
  have hb : (∑ i ∈ range (C+R-t), payout a m (C+d) R (i+1) t) =
      (C+R-t)*(a+1-(C+d)-t) := by
    have h := sum_congr (s₁:=range (C+R-t)) (s₂:=range (C+R-t)) rfl
      (f:=fun i => payout a m (C+d) R (i+1) t)
      (g:=fun _ => a+1-(C+d)-t) (by
        intro i hi;rw [mem_range] at hi;unfold payout;omega)
    rw [h,sum_const,card_range,smul_eq_mul]
  have hu : 2*(triangle t:ℤ) = (t:ℤ)*(t+1) := by exact_mod_cast triangle_twice t
  rw [hb,high_head (by omega) (by omega) (by omega) ht,spread]
  push_cast [Nat.cast_sub (show R≥t by omega),Nat.cast_sub (show t≤C+R by omega),
    Nat.cast_sub (show C+d≤a+1 by omega),Nat.cast_sub (show R-t≤a by omega),
    Nat.cast_sub (show C+d≤a-(R-t) by omega),Nat.cast_sub (show 2*t≤C+d+R by omega),
    Nat.cast_sub (show t≤a+1-(C+d) by omega)]
  linear_combination hu

def piece (a P R d n : ℤ) :=
  n*(-6*P*R-6*P*d+9*P*n-9*P-6*R^2+12*R*n-12*R+6*a*d-3*a*n+3*a-3*d*n+9*d-5*n^2+6*n-1)

def strip (a P R d : ℤ) :=
  (R+1)*(3*P*R-6*P*d+R^2-3*R*a-3*R*d-4*R+6*a*d+6*d)

theorem spread_sum (a P R d n : ℕ) :
    3*(∑ t ∈ range n, spread a P R d t) = piece a P R d n := by
  induction n with
  | zero => simp [piece]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    unfold spread piece;ring

theorem high_change (hc : 2≤C) (hr : R≤k) (he : k≤C)
    (ha : 2*(2*C+R+3*d)≤a) (hm : a+2*(2*C+R+3*d)≤m) :
    6*((total a m C R k d:ℤ)-total a m (C-1) (R+2) k d - ridge a m (C+d) R) =
      strip a (C+d:ℕ) R d := by
  have h := total_step hc hr he ha (by omega : 3*(2*C+R+3*d)≤2*m)
  rw [before_formula hr he,origin_total] at h
  have hs := spread_sum a (C+d) R d (R+1)
  have hs' : piece a (C+d:ℕ) R d (R+1:ℕ)=strip a (C+d:ℕ) R d := by
    rw [Nat.cast_add (m:=R),Nat.cast_one];unfold piece strip;ring
  rw [hs'] at hs
  have ht : 2*((∑ t ∈ range (R+1),head a m (C+d) R t : ℕ) -
      (ridge a m (C+d) R:ℤ) - (countAt a m C R d:ℤ)) =
      ∑ t ∈ range (R+1),spread a (C+d:ℕ) R d t := by
    rw [ridge_eq,countAt]
    simp only [Nat.cast_sum,←sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun t th => ?_
    rw [mem_range] at th
    simpa only [Nat.cast_sum] using high_row (hr.trans he) ha hm (t:=t) (by omega)
  unfold countAt at ht
  omega
end Aster71.Hinge

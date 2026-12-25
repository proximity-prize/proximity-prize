import ProximityPrize.SubmissionLower.HingeBase
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Aster71.Hinge
open Finset
variable {C R m n k t d P : ℕ}

theorem front_pairs (h : 3*(2*C+R)≤2*m) (hc : R≤C) (hk : k+t≤R) :
    (∑ i ∈ range (2*k), (gross m R t (i+1):ℤ)) =
      k*(2*(m:ℤ)+2*R-6*t-3*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ : (gross m R t (2*k+1):ℤ) = (m:ℤ)+1+R-(3*(k:ℤ)+2+3*t) := by
      unfold gross;omega
    have h₂ : (gross m R t (2*k+1+1):ℤ) = (m:ℤ)+1+R-(3*(k:ℤ)+3+3*t) := by
      unfold gross;omega
    rw [show 2*(k+1)=2*k+1+1 by omega,sum_range_succ,sum_range_succ,h₁,h₂,ih (by omega)]
    push_cast
    ring

theorem back_pairs (h : 3*(2*C+R)≤2*m) (hc : R≤C) (ht : t≤R) (hk : k+R≤C+t) :
    (∑ i ∈ range k, (gross m R t (2*(R-t)+i+1):ℤ)) =
      k*((m:ℤ)-2*R-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ : (gross m R t (2*(R-t)+k+1):ℤ) = (m:ℤ)+1-2*R-2*(k+1:ℤ) := by
      unfold gross;omega
    rw [sum_range_succ,h₁,ih (by omega)]
    push_cast
    ring

def quad (m C R t : ℤ) : ℤ :=
  (R-t)*(2*m-R-3*t) + (C-R+t)*(m-C-R-t)

theorem gross_sum (hm : 3*(2*C+R)≤2*m) (hc : R≤C) (ht : t≤R) :
    (∑ i ∈ range (C+R-t), (gross m R t (i+1):ℤ)) = quad m C R t := by
  rw [show C+R-t=2*(R-t)+(C+t-R) by omega,sum_range_add,
    front_pairs hm hc (by omega),back_pairs hm hc ht (by omega)]
  rw [Nat.cast_sub ht,Nat.cast_sub (show R≤C+t by omega),Nat.cast_add,quad]
  ring

def sumPoly (m C R n : ℤ) : ℤ :=
  n*(3*(m^2 + m - 2*(R+C)*m + 2*C^2)
    + 6*(C+R)*(n-1) - (n-1)*(2*n-1))

theorem signed_sum (m C R n : ℕ) :
    6*(∑ i ∈ range n, (((m:ℤ)-i)*((m:ℤ)-i+1)+(i:ℤ)*(i+1)-2*quad m C R i)) =
      2*sumPoly m C R n := by
  induction n with
  | zero => simp [sumPoly]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    unfold sumPoly quad
    ring

theorem signed_layer (hm : 3*(2*C+R)≤2*m) (hc : R≤C) :
    6*((whole m R:ℤ)-unsigned m C R) = sumPoly m C R (R+1) := by
  have he := signed_sum m C R (R+1)
  have ht : 2*((whole m R:ℤ)-unsigned m C R) =
      ∑ i ∈ range (R+1), (((m:ℤ)-i)*((m:ℤ)-i+1)+(i:ℤ)*(i+1)-2*quad m C R i) := by
    unfold whole unsigned
    simp only [Nat.cast_sum,←sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hl : i≤m := by omega
    have hall (v : ℕ) : 2*(triangle v:ℤ)=(v:ℤ)*(v+1) := by
      exact_mod_cast triangle_twice v
    rw [gross_sum hm hc (by omega),Nat.cast_add,mul_sub,mul_add,hall,hall,Nat.cast_sub hl]
  rw [←ht,Nat.cast_add,Nat.cast_one] at he
  omega

def stepPoly (m P R : ℤ) : ℤ :=
  (R+1)*(R+2)*(2*R^2-2*R*m+2*R+3*m^2-6*m*P+3*m+6*P^2)

def partialPoly (m P R n : ℤ) : ℤ :=
  stepPoly m P R - stepPoly m (P-n) (R-n)

end Aster71.Hinge

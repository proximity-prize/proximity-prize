import ProximityPrize.SubmissionLower.Arc021
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.UpperCut
open Finset
open scoped Classical
variable {i j m n r s t : ℕ}

/-- The integral and its upper endpoint differ by at most one initial height. -/
theorem wedge_sum (h : r ≤ 4*n) :
    (r:ℤ)^2 ≤ 8 * ∑ s ∈ range n, ((r-4*s:ℕ):ℤ) ∧
    8 * ∑ s ∈ range n, ((r-4*s:ℕ):ℤ) ≤ (r:ℤ)^2+8*r := by
  induction n generalizing r with
  | zero =>
    have : r=0 := by omega
    simp [this]
  | succ n ih =>
    rw [sum_range_succ']
    have hp (s : ℕ) : r-4*(s+1)=r-4-4*s := by omega
    simp only [hp,mul_zero,tsub_zero]
    obtain ⟨h₁,h₂⟩ := ih (r:=r-4) (by omega)
    by_cases hr : 4 ≤ r
    · rw [Nat.cast_sub hr] at h₁ h₂
      push_cast at h₁ h₂
      constructor <;> linarith
    have hz : r-4=0 := by omega
    simp only [hz,zero_tsub,Nat.cast_zero,sum_const_zero,zero_add]
    interval_cases r <;> norm_num

def release (r j s : ℕ) := r-j-4*s
def reserve (r j s : ℕ) := if 19400 ≤ s+j then r-19400-4*(s+j-19400) else 0

theorem reserve_sum (hj : j < 19400) :
    (∑ s ∈ range 24000, (reserve r j s:ℤ)) =
      ∑ s ∈ range (24000-(19400-j)), ((r-19400-4*s:ℕ):ℤ) := by
  conv_lhs => rw [show 24000=19400-j+(24000-(19400-j)) by omega,sum_range_add]
  rw [sum_eq_zero (f:=fun s => (reserve r j s:ℤ)) (s:=range (19400-j)) ?_,zero_add]
  · refine sum_congr rfl fun s hs => ?_
    rw [reserve,ite_eq_left (by omega),show 19400-j+s+j-19400=s by omega]
  intro s hs
  rw [mem_range] at hs
  rw [reserve,ite_eq_right (by omega),Nat.cast_zero]

/-- A lower bound for one row, with parity rounded in opposite directions. -/
def income (r j : ℤ) := j*(r-j)^2-(j+2)*((r-19400)^2+8*(r-19400))
theorem row_lower (hr : 26030 ≤ r) (hr' : r ≤ 35650) (hj : j < 19400) :
    income r j ≤ 16 * ∑ _d ∈ range (j/2+1), ∑ s ∈ range 24000,
      ((release r j s:ℤ)-(reserve r j s:ℤ)) := by
  rw [sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,reserve_sum hj]
  obtain ⟨h₁,_⟩ := wedge_sum (r:=r-j) (n:=24000) (by omega)
  obtain ⟨_,h₂⟩ := wedge_sum (r:=r-19400) (n:=24000-(19400-j)) (by omega)
  unfold income release
  have hh : (j:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) := by omega
  have hv : 2*((j/2+1:ℕ):ℤ) ≤ (j:ℤ)+2 := by omega
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) by omega)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) by omega)
  have h₅ := mul_le_mul_of_nonneg_right hh (sq_nonneg ((r:ℤ)-j))
  have h₆ := mul_le_mul_of_nonneg_right hv
    (show 0 ≤ ((r:ℤ)-19400)^2+8*((r:ℤ)-19400) by
      have : (0:ℤ) ≤ (r:ℤ)-19400 := by omega
      positivity)
  rw [Nat.cast_sub (show j ≤ r by omega)] at h₃
  rw [Nat.cast_sub (show 19400 ≤ r by omega)] at h₄
  norm_num only [Nat.cast_ofNat] at h₄
  linarith only [h₃,h₄,h₅,h₆]

/-- Summing the cubic in the pair weight and then the quadratic in height. -/
def prefixIncome (r l : ℤ) :=
  6*l*(l-1)*r^2-4*r*l*(l-1)*(2*l-1)+3*l^2*(l-1)^2-
    (6*l*(l-1)+24*l)*((r-19400)^2+8*(r-19400))

theorem row_sum (r : ℤ) (l : ℕ) :
    12*(∑ j ∈ range l, income r j) = prefixIncome r l := by
  induction l with
  | zero => simp [prefixIncome]
  | succ l ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    unfold prefixIncome income
    ring

def allIncome (i : ℤ) :=
  6*i*335139294728544000+3*i*(i-1)*29181293527200+i*(i-1)*(i-2)*(-931200)

theorem total_sum (n : ℕ) :
    72*(∑ i ∈ range n, ∑ j ∈ range 19400, income ((26030+i:ℕ):ℤ) j) = allIncome n := by
  induction n with
  | zero => simp [allIncome]
  | succ i ih =>
    rw [sum_range_succ,mul_add,ih,show (72:ℤ)=6*12 by norm_num,mul_assoc,row_sum]
    unfold allIncome prefixIncome
    push_cast
    ring

theorem total_bound :
    (23826354145550619375:ℤ) ≤
      ∑ i ∈ range 9621, ∑ j ∈ range 19400, ∑ _d ∈ range (j/2+1), ∑ s ∈ range 24000,
        ((release (26030+i) j s:ℤ)-(reserve (26030+i) j s:ℤ)) := by
  have hh := total_sum 9621
  rw [show allIncome (9621:ℕ)=27447959975674313520000 by norm_num [allIncome]] at hh
  have h := sum_le_sum (s:=range 9621) (fun i hi =>
    sum_le_sum (s:=range 19400) (fun j hj => row_lower (r:=26030+i)
      (by omega) (by rw [mem_range] at hi; omega) (mem_range.mp hj)))
  simp only [←Finset.mul_sum] at h
  omega

end Aster71.Contact.UpperCut
end

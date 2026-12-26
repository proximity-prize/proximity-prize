-- LargeSum
import ProximityPrize.SubmissionLower.Arc021
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.LargeCut
open Finset
open scoped Classical
variable {i j m n r s t y : ℕ}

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
def reserve (y r j s : ℕ) := if y ≤ s+j then r-y-4*(s+j-y) else 0

theorem reserve_sum (hy : y ≤ 236500) (hj : j < y) :
    (∑ s ∈ range (300000-j), (reserve y r j s:ℤ)) =
      ∑ s ∈ range ((300000-j)-(y-j)), ((r-y-4*s:ℕ):ℤ) := by
  conv_lhs => rw [show (300000-j)=y-j+((300000-j)-(y-j)) by omega,sum_range_add]
  rw [sum_eq_zero (f:=fun s => (reserve y r j s:ℤ)) (s:=range (y-j)) ?_,zero_add]
  · refine sum_congr rfl fun s hs => ?_
    rw [reserve,ite_eq_left (by omega),show y-j+s+j-y=s by omega]
  intro s hs
  rw [mem_range] at hs
  rw [reserve,ite_eq_right (by omega),Nat.cast_zero]

/-- A lower bound for one row, with parity rounded in opposite directions. -/
def income (y r j : ℤ) := j*(r-j)^2-(j+2)*((r-y)^2+8*(r-y))
theorem row_lower (hy : y ≤ 236500) (hr : 261284 ≤ r) (hr' : r ≤ 442000) (hj : j < y) :
    income y r j ≤ 16 * ∑ _d ∈ range (j/2+1), ∑ s ∈ range (300000-j),
      ((release r j s:ℤ)-(reserve y r j s:ℤ)) := by
  rw [sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,reserve_sum hy hj]
  obtain ⟨h₁,_⟩ := wedge_sum (r:=r-j) (n:=(300000-j)) (by omega)
  obtain ⟨_,h₂⟩ := wedge_sum (r:=r-y) (n:=(300000-j)-(y-j)) (by omega)
  unfold income release
  have hh : (j:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) := by omega
  have hv : 2*((j/2+1:ℕ):ℤ) ≤ (j:ℤ)+2 := by omega
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) by omega)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) by omega)
  have h₅ := mul_le_mul_of_nonneg_right hh (sq_nonneg ((r:ℤ)-j))
  have h₆ := mul_le_mul_of_nonneg_right hv
    (show 0 ≤ ((r:ℤ)-y)^2+8*((r:ℤ)-y) by
      have : (0:ℤ) ≤ (r:ℤ)-y := by omega
      positivity)
  rw [Nat.cast_sub (show j ≤ r by omega)] at h₃
  rw [Nat.cast_sub (show y ≤ r by omega)] at h₄
  linarith only [h₃,h₄,h₅,h₆]

/-- Summing the cubic in the pair weight and then the quadratic in height. -/
def prefixIncome (y r l : ℤ) :=
  6*l*(l-1)*r^2-4*r*l*(l-1)*(2*l-1)+3*l^2*(l-1)^2-
    (6*l*(l-1)+24*l)*((r-y)^2+8*(r-y))

theorem row_sum (y r : ℤ) (l : ℕ) :
    12*(∑ j ∈ range l, income y r j) = prefixIncome y r l := by
  induction l with
  | zero => simp [prefixIncome]
  | succ l ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    unfold prefixIncome income
    ring


def allIncome (y r n : ℤ) : ℤ :=
  let f := fun i => prefixIncome y (r+i) y
  6*n*f 0 + 3*n*(n-1)*(f 1-f 0) + n*(n-1)*(n-2)*(f 2-2*f 1+f 0)

theorem total_sum (r y n : ℕ) :
    72*(∑ i ∈ range n, ∑ j ∈ range y, income y ((r+i:ℕ):ℤ) j) = allIncome y r n := by
  induction n with
  | zero => simp [allIncome]
  | succ i ih =>
    rw [sum_range_succ,mul_add,ih,show (72:ℤ)=6*12 by norm_num,mul_assoc,row_sum]
    unfold allIncome prefixIncome
    push_cast
    ring

def notch (i : ℕ) :=
  if i < 19928 then 236498 else
  if i < 40590 then 215782 else
  if i < 61892 then 194451 else
  if i < 84297 then 172397 else
  if i < 109212 then 148685 else
  if i < 139307 then 121104 else 85349

theorem notch_hi (i : ℕ) : notch i ≤ 236500 := by
  unfold notch
  split_ifs <;> decide

theorem notch_mono : Antitone notch := by
  intro i j hij
  unfold notch
  split_ifs <;> omega

def gainRow (i : ℕ) := ∑ j ∈ range (notch i), income (notch i) ((261284+i:ℕ):ℤ) j

theorem add_band (a n y : ℕ) (ok : ∀ i < n, notch (a+i) = y) :
    72*(∑ i ∈ range (a+n), gainRow i) =
      72*(∑ i ∈ range a, gainRow i) + allIncome y (261284+a:ℕ) n := by
  rw [sum_range_add, mul_add, ← total_sum]
  refine congrArg (_ + ·) (congrArg (72 * ·) (sum_congr rfl fun i hi => ?_))
  rw [gainRow,ok i (mem_range.mp hi), ← Nat.add_assoc]

theorem credit : 16*3046606698922688038004371 ≤ ∑ i ∈ range 179817,gainRow i := by
  have step0 := add_band 0 19928 236498 (by intro i h; unfold notch; split_ifs <;> omega)
  have step1 := add_band 19928 20662 215782 (by intro i h; unfold notch; split_ifs <;> omega)
  have step2 := add_band 40590 21302 194451 (by intro i h; unfold notch; split_ifs <;> omega)
  have step3 := add_band 61892 22405 172397 (by intro i h; unfold notch; split_ifs <;> omega)
  have step4 := add_band 84297 24915 148685 (by intro i h; unfold notch; split_ifs <;> omega)
  have step5 := add_band 109212 30095 121104 (by intro i h; unfold notch; split_ifs <;> omega)
  have step6 := add_band 139307 40510 85349 (by intro i h; unfold notch; split_ifs <;> omega)
  refine le_of_mul_le_mul_left ?_ (by decide : (0:ℤ)<72)
  rw [show 179817 = 139307+40510 by decide, step6,
      show 139307 = 109212+30095 by decide, step5,
      show 109212 = 84297+24915 by decide, step4,
      show 84297 = 61892+22405 by decide, step3,
      show 61892 = 40590+21302 by decide, step2,
      show 40590 = 19928+20662 by decide, step1,
      show 19928 = 0+19928 by decide, step0]
  rw [sum_range_zero]
  decide +kernel

theorem total_bound :
    (3046606698922688038004371:ℤ) ≤
      ∑ i ∈ range 179817, ∑ j ∈ range (notch i), ∑ _d ∈ range (j/2+1), ∑ s ∈ range (300000-j),
        ((release (261284+i) j s:ℤ)-(reserve (notch i) (261284+i) j s:ℤ)) := by
  have hh := credit
  unfold gainRow at hh
  have h := sum_le_sum (s:=range 179817) (fun i hi =>
    sum_le_sum (s:=range (notch i)) (fun j hj => row_lower (r:=261284+i) (notch_hi i)
      (by omega) (by rw [mem_range] at hi;omega) (mem_range.mp hj)))
  simp only [←Finset.mul_sum] at h
  exact le_of_mul_le_mul_left (hh.trans h) (by decide : (0:ℤ)<16)

end Aster71.Contact.LargeCut
end

namespace Aster71.Biv
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 36000 in
theorem large_cost : Contact.cost 1440000 630000 630000 1071284 = 2348931896981640941958948367 := by
  rewrite [cost_fast (by decide)]
  decide +kernel
end Aster71.Biv

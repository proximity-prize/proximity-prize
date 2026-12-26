-- ShortSum
import ProximityPrize.SubmissionLower.Arc021
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.ShortCut
open Finset
open scoped Classical
variable {i j m n r s t y : ℕ}

/-- The integral and its upper endpoint differ by at most one initial height. -/
theorem wedge_sum (h : r ≤ 4*n) :
    (r:ℤ)^2+4*r ≤ 8 * ∑ s ∈ range n, ((r-4*s:ℕ):ℤ) ∧
    8 * ∑ s ∈ range n, ((r-4*s:ℕ):ℤ) ≤ (r:ℤ)^2+4*r+4 := by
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

theorem reserve_sum (hy : y ≤ 1200) (hj : j < y) :
    (∑ s ∈ range (1642-j), (reserve y r j s:ℤ)) =
      ∑ s ∈ range ((1642-j)-(y-j)), ((r-y-4*s:ℕ):ℤ) := by
  conv_lhs => rw [show (1642-j)=y-j+((1642-j)-(y-j)) by omega,sum_range_add]
  rw [sum_eq_zero (f:=fun s => (reserve y r j s:ℤ)) (s:=range (y-j)) ?_,zero_add]
  · refine sum_congr rfl fun s hs => ?_
    rw [reserve,ite_eq_left (by omega),show y-j+s+j-y=s by omega]
  intro s hs
  rw [mem_range] at hs
  rw [reserve,ite_eq_right (by omega),Nat.cast_zero]

/-- The unused parity unit at an even index pays for the next odd index. -/
def saving (y r j : ℤ) := (r-j)^2-(r-y)^2+4*(y-j-1)
def income (y r j : ℤ) := (2*j+3)*saving y r j
def slack (y r j : ℕ) : ℤ := if j%2=1 ∧ j<y then saving y r j else 0

theorem row_lower (hy : y ≤ 1200) (hr : 1325 ≤ r) (hr' : r ≤ 2029) (hj : j < y) :
    income y r j + slack y r (j+1) - slack y r j ≤
      32 * ∑ _d ∈ range (j/2+1), ∑ s ∈ range (1642-j),
      ((release r j s:ℤ)-(reserve y r j s:ℤ)) := by
  rw [sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,reserve_sum hy hj]
  obtain ⟨h₁,_⟩ := wedge_sum (r:=r-j) (n:=(1642-j)) (by omega)
  obtain ⟨_,h₂⟩ := wedge_sum (r:=r-y) (n:=(1642-j)-(y-j)) (by omega)
  unfold income release
  rw [Nat.cast_sub (show j ≤ r by omega)] at h₁
  rw [Nat.cast_sub (show y ≤ r by omega)] at h₂
  have ht : saving y r j ≤ 8 * ∑ s ∈ range (1642-j), ((r-j-4*s:ℕ):ℤ) -
      8 * ∑ s ∈ range ((1642-j)-(y-j)), ((r-y-4*s:ℕ):ℤ) := by
    unfold saving;linarith only [h₁,h₂]
  have hv := mul_le_mul_of_nonneg_left ht (show (0:ℤ) ≤ 4*((j/2+1:ℕ):ℤ) by omega)
  have hp : 0 ≤ saving y r j := by
    unfold saving
    have hm : (0:ℤ) ≤ ((y:ℤ)-j)*(2*r-y-j) := mul_nonneg (by omega) (by omega)
    linarith only [hm,show (j:ℤ)+1 ≤ y by omega]
  have hm : saving y r (j+1:ℕ) ≤ saving y r j := by
    unfold saving
    push_cast
    linarith only [show (j:ℤ) ≤ r by omega]
  by_cases ho : j%2=1
  · rw [slack,ite_eq_right (by omega),slack,ite_eq_left ⟨ho,hj⟩]
    nth_rw 1 [show 4*((j/2+1:ℕ):ℤ) = 2*j+2 by omega] at hv
    linarith only [hv]
  rw [slack,slack,ite_eq_right (show ¬(j%2=1 ∧ j<y) by omega)]
  nth_rw 1 [show 4*((j/2+1:ℕ):ℤ) = 2*j+4 by omega] at hv
  split_ifs <;> linarith only [hv,hp,hm]

theorem rows_lower (hy : y ≤ 1200) (hr : 1325 ≤ r) (hr' : r ≤ 2029) :
    (∑ j ∈ range y,income y r j) ≤
      32 * ∑ j ∈ range y, ∑ _d ∈ range (j/2+1), ∑ s ∈ range (1642-j),
        ((release r j s:ℤ)-(reserve y r j s:ℤ)) := by
  have h (l : ℕ) (hl : l ≤ y) :
      (∑ j ∈ range l,income y r j)+slack y r l ≤
        32 * ∑ j ∈ range l, ∑ _d ∈ range (j/2+1), ∑ s ∈ range (1642-j),
          ((release r j s:ℤ)-(reserve y r j s:ℤ)) := by
    induction l with
    | zero => simp [slack]
    | succ j ih =>
      rw [sum_range_succ,sum_range_succ]
      linarith only [ih (by omega),row_lower hy hr hr' (show j<y by omega)]
  simpa [slack] using h y le_rfl

def prefixIncome (y r l : ℤ) :=
  2*(6*l*(l-1)*r^2-4*r*l*(l-1)*(2*l-1)+3*l^2*(l-1)^2)+
    3*(12*l*r^2-12*r*l*(l-1)+2*l*(l-1)*(2*l-1))+
    (12*l*(l-1)+36*l)*(4*(y-1)-(r-y)^2)-16*l*(l-1)*(2*l-1)-72*l*(l-1)

theorem row_sum (y r : ℤ) (l : ℕ) :
    12*(∑ j ∈ range l, income y r j) = prefixIncome y r l := by
  induction l with
  | zero => simp [prefixIncome]
  | succ l ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    unfold prefixIncome income saving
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
  if i < 63 then 1200 else
  if i < 136 then 1129 else
  if i < 220 then 1048 else
  if i < 317 then 953 else
  if i < 429 then 843 else
  if i < 557 then 714 else 557

theorem notch_hi (i : ℕ) : notch i ≤ 1200 := by
  unfold notch
  split_ifs <;> decide

theorem notch_mono : Antitone notch := by
  intro i j hij
  unfold notch
  split_ifs <;> omega

def gainRow (i : ℕ) := ∑ j ∈ range (notch i), income (notch i) ((1325+i:ℕ):ℤ) j

theorem add_band (a n y : ℕ) (ok : ∀ i < n, notch (a+i) = y) :
    72*(∑ i ∈ range (a+n), gainRow i) =
      72*(∑ i ∈ range a, gainRow i) + allIncome y (1325+a:ℕ) n := by
  rw [sum_range_add, mul_add, ← total_sum]
  refine congrArg (_ + ·) (congrArg (72 * ·) (sum_congr rfl fun i hi => ?_))
  rw [gainRow,ok i (mem_range.mp hi), ← Nat.add_assoc]

theorem credit : 32*8895142250549 ≤ ∑ i ∈ range 704,gainRow i := by
  have step0 := add_band 0 63 1200 (by intro i h; unfold notch; split_ifs <;> omega)
  have step1 := add_band 63 73 1129 (by intro i h; unfold notch; split_ifs <;> omega)
  have step2 := add_band 136 84 1048 (by intro i h; unfold notch; split_ifs <;> omega)
  have step3 := add_band 220 97 953 (by intro i h; unfold notch; split_ifs <;> omega)
  have step4 := add_band 317 112 843 (by intro i h; unfold notch; split_ifs <;> omega)
  have step5 := add_band 429 128 714 (by intro i h; unfold notch; split_ifs <;> omega)
  have step6 := add_band 557 147 557 (by intro i h; unfold notch; split_ifs <;> omega)
  refine le_of_mul_le_mul_left ?_ (by decide : (0:ℤ)<72)
  rw [show 704 = 557+147 by decide, step6,
      show 557 = 429+128 by decide, step5,
      show 429 = 317+112 by decide, step4,
      show 317 = 220+97 by decide, step3,
      show 220 = 136+84 by decide, step2,
      show 136 = 63+73 by decide, step1,
      show 63 = 0+63 by decide, step0]
  rw [sum_range_zero]
  decide +kernel

theorem total_bound :
    (8895142250549:ℤ) ≤
      ∑ i ∈ range 704, ∑ j ∈ range (notch i), ∑ _d ∈ range (j/2+1), ∑ s ∈ range (1642-j),
        ((release (1325+i) j s:ℤ)-(reserve (notch i) (1325+i) j s:ℤ)) := by
  have hh := credit
  unfold gainRow at hh
  have h := sum_le_sum (s:=range 704) (fun i hi =>
    rows_lower (r:=1325+i) (notch_hi i) (by omega)
      (by rw [mem_range] at hi;omega))
  simp only [←Finset.mul_sum] at h
  exact le_of_mul_le_mul_left (hh.trans h) (by decide : (0:ℤ)<32)

end Aster71.Contact.ShortCut
end

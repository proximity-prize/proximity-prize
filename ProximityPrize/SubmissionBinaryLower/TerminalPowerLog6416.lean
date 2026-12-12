import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalGlobalSums6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E

/-- At a zero of v+1, an even order costs no derivative loss. -/
theorem log_even_near6416 (x : F) {v : E} (vn : v≠0) (dv : rationalDerivative v≠0)
    (ne : v+1≠0) (h : 4 ≤ ord x (v+1)) :
    4 ≤ ord x (rationalDerivative v/v) := by
  have unit : ord x v=0 := by
    have e : 1+(v+1)=v := by rw [add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    have a := ord_add_of_lt x (one_ne_zero : (1:E)≠0) ne (by rw [ord_one]; omega)
    rw [e,ord_one] at a
    exact a.2
  have d : rationalDerivative (v+1)=rationalDerivative v := by
    rw [rationalDerivative_add,←map_one ι,rationalDerivative_algebraMap,derivative_one,map_zero,add_zero]
  rw [ord_div x dv vn,unit,sub_zero,←d]
  have lo := rational_derivative_lower_order x ne (d.symm ▸ dv)
  omega

theorem power_log_bounds6416 (x : F) {v U : E} (vn : v≠0) (dv : rationalDerivative v≠0)
    (i : ℕ) (eq : U=v^(2^i)) (a b zd : ℤ)
    (near : min a b ≤ 4*ord x (U+1)) (dd : 8*((2^i:ℕ):ℤ) ∣ zd) :
    let I : ℤ := (2^i:ℕ)
    let az := ord x U
    let L := 4*I*ord x (rationalDerivative v/v);
    -4*I ≤ L ∧
    (az ≤ 5*I ∨ 7*I ≤ az ∨ 0 ≤ L) ∧
    (0 ≤ L ∨ 4*I ≤ 4*az-zd ∨ 4*az-zd ≤ -4*I) ∧
    (a ≤ 12*I ∨ b ≤ 12*I ∨ 16*I ≤ L) ∧
    (4*az-zd ≤ L ∨ zd-4*az ≤ L) ∧
    (a ≤ L+4*I ∨ b ≤ L+4*I) := by
  let I : ℤ := (2^i:ℕ)
  let m := ord x (rationalDerivative v/v)
  let w := ord x v
  have ip : 0<I := by unfold I; positivity
  have ordU : ord x U=I*w := by rw [eq,ord_pow x vn]
  have lo : -(w%2)≤m := terminal_log_lower x vn dv
  have mn := mul_le_mul_of_nonneg_left (show -1≤m by omega) (show 0≤4*I by omega)
  have small : -4*I ≤ 4*I*m := by linarith only [mn]
  have far : 4*I≤4*ord x U-zd ∨ 4*ord x U-zd≤-4*I ∨ 0≤4*I*m := by
    by_cases z : 0≤m
    · exact Or.inr (Or.inr (mul_nonneg (by omega) z))
    obtain ⟨k,h⟩ := dd
    change zd=8*I*k at h
    have ord : w-2*k≤-1 ∨ 1≤w-2*k := by omega
    rw [ordU,h]
    rcases ord with h|h
    · right; left; nlinarith only [mul_le_mul_of_nonneg_left h ip.le]
    · left; nlinarith only [mul_le_mul_of_nonneg_left h ip.le]
  change -4*I ≤ 4*I*m ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨small,?_,?_,?_,?_,?_⟩
  · change ord x U≤5*I ∨ 7*I≤ord x U ∨ 0≤4*I*m
    rw [ordU]
    rcases (show w≤5 ∨ 7≤w ∨ 0≤m by omega) with h|h|h
    · left; nlinarith only [mul_le_mul_of_nonneg_left h ip.le]
    · right; left; nlinarith only [mul_le_mul_of_nonneg_left h ip.le]
    · exact Or.inr (Or.inr (mul_nonneg (by omega) h))
  · change 0≤4*I*m ∨ 4*I≤4*ord x U-zd ∨ 4*ord x U-zd≤-4*I
    omega
  · change a≤12*I ∨ b≤12*I ∨ 16*I≤4*I*m
    by_cases h : min a b≤12*I
    · omega
    have nv : v+1≠0 := by
      intro he
      have t := (eq_neg_of_add_eq_zero_left he).trans (CharTwo.neg_eq _)
      apply dv
      rw [t,←map_one ι,rationalDerivative_algebraMap,derivative_one,map_zero]
    have o : ord x (U+1)=I*ord x (v+1) := by
      have u : U+1=(v+1)^(2^i) := by rw [eq,add_pow_char_pow _ _ 2 i,one_pow]
      rw [u,ord_pow x nv]
    have four : 4≤ord x (v+1) := by
      by_contra! low
      have bad := mul_le_mul_of_nonneg_left (show ord x (v+1)≤3 by omega) ip.le
      rw [o] at near
      omega
    have high : 4≤m := log_even_near6416 x vn dv nv four
    right; right
    nlinarith only [mul_le_mul_of_nonneg_left high ip.le]
  · change 4*ord x U-zd≤4*I*m ∨ zd-4*ord x U≤4*I*m
    omega
  · change a≤4*I*m+4*I ∨ b≤4*I*m+4*I
    have t := terminal_log_site x vn dv i eq 1 (min a b) 0 (4*ord x U)
      (by decide) (dvd_zero _) (by omega) (fun _ _ => near) (by omega)
    change min a b - 4*I ≤ 4*I*m at t
    omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

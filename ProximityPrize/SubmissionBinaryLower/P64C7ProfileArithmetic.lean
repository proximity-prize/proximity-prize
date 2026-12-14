import ProximityPrize.SubmissionBinaryLower.GroupOfP64C7All
import ProximityPrize.SubmissionBinaryLower.P64Aux
set_option Elab.async false

/-!
# The coefficient-count inequality behind the low-bias profile

All constants are integers. The interpolation count is evaluated by a closed
sum, and its remainder is bounded symbolically.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7ProfileArithmetic

theorem twice_mbox (W : ℕ) :
    2 * (P64Surf.Mbox W : ℤ) =
      ((W / 1048575 : ℕ) + 1 : ℤ) * (2 * W + 2 - 1048575 * (W / 1048575 : ℕ)) := by
  let J := W / 1048575
  have hj : 1048575 * J ≤ W := by simpa [J, Nat.mul_comm] using Nat.div_mul_le_self W 1048575
  have ht : ∀ j ∈ Finset.range (J + 1), ((W - 1048575 * j + 1 : ℕ) : ℤ) =
      (W : ℤ) + 1 - 1048575 * j := by
    intro j hmem
    have hj' : 1048575 * j ≤ W :=
      (Nat.mul_le_mul_left _ (by have := Finset.mem_range.mp hmem; omega)).trans hj
    rw [Nat.cast_add, Nat.cast_sub hj']
    push_cast
    ring
  have he : (P64Surf.Mbox W : ℤ) = ∑ j ∈ Finset.range (J + 1), ((W : ℤ) + 1 - 1048575 * j) := by
    unfold P64Surf.Mbox
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl ht
  have hs := P64Interp.six_mul_sum_range 1 0 ((W : ℤ) + 1) 1048575 (J + 1)
  simp only [zero_mul, sub_zero, one_mul, Nat.cast_add, Nat.cast_one] at hs
  change 2 * (P64Surf.Mbox W : ℤ) = ((J : ℤ) + 1) * (2 * W + 2 - 1048575 * J)
  rw [he]
  nlinarith only [hs]

theorem mbox_quadratic_lower (W : ℕ) :
    (W : ℤ) ^ 2 + 1048577 * W ≤ 2097150 * (P64Surf.Mbox W : ℤ) := by
  let J := W / 1048575
  let r := W % 1048575
  have he : (W : ℤ) = 1048575 * J + r := by
    exact_mod_cast (Nat.div_add_mod W 1048575).symm
  have hr : (r : ℤ) < 1048575 := by exact_mod_cast Nat.mod_lt W (by norm_num : 0 < 1048575)
  have hp : (0 : ℤ) ≤ (1048575 - r) * (r + 2) := mul_nonneg (by omega) (by positivity)
  have hs := twice_mbox W
  change 2 * (P64Surf.Mbox W : ℤ) = ((J : ℤ) + 1) * (2 * W + 2 - 1048575 * J) at hs
  rw [he] at hs ⊢
  nlinarith only [hs, hp]

theorem con_term (μ : ℕ) :
    (((4 * μ - 1) * (4 * μ - 1 + 1) / 2 : ℕ) : ℤ) = 8 * (μ : ℤ) ^ 2 - 2 * μ := by
  by_cases hμ : μ = 0
  · simp [hμ]
  have hsub : 1 ≤ 4 * μ := by omega
  have he : (4 * μ - 1) * (4 * μ - 1 + 1) / 2 = 2 * μ * (4 * μ - 1) := by
    rw [Nat.sub_add_cancel hsub]
    calc _ = (2 * μ * (4 * μ - 1)) * 2 / 2 := by congr 1; ring
      _ = _ := Nat.mul_div_cancel _ (by norm_num)
  rw [he]
  push_cast
  rw [Nat.cast_sub hsub]
  push_cast
  ring



end P64C7ProfileArithmetic
end ProximityPrize.SubmissionBinaryLower

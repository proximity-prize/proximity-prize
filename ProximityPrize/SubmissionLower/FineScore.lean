import ProximityPrize.SubmissionLower.RadiusInterval

/-!
The exact real exponent here is slightly larger than 7118/100. The proof
uses a smaller rational in the same interval so the integer powers have
short bases. The reduction to powers adapts the Koala7114 calculation in
patternrecognition9-del's Query7108 (PR 1014).
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace RadiusInterval
open ProximityPrize.Benchmark
open scoped NNReal
noncomputable section

/-- A certificate at the interior point 18592/58125. -/
theorem finePower :
    (39533 : ℕ) ^ (128 * 4531) * 2 ^ 322521 ≤ 58125 ^ (128 * 4531) := by
  decide +kernel

theorem fineScore :
    (1 - claimedRadius num den) ^ IRSProfile.repetitions ≤
      (2 : ℝ≥0) ^ (-((322521 : ℝ) / 4531)) := by
  have interior : claimedRadius 18592 58125 ≤ claimedRadius num den := by
    unfold num den claimedRadius
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
  refine (pow_le_pow_left' (tsub_le_tsub_left interior 1) _).trans ?_
  have complement : 1 - claimedRadius 18592 58125 = (39533 : ℝ≥0) / 58125 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (by rw [claimedRadius, div_le_iff₀ (by positivity)]; norm_num)]
    norm_num [claimedRadius]
  have h : (0 : ℝ) < ((4531 : ℕ) : ℝ) := by norm_num
  apply (NNReal.rpow_le_rpow_iff h).mp
  rw [← NNReal.rpow_mul, neg_mul, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num),
      NNReal.rpow_neg, show (322521 : ℝ) = ((322521 : ℕ) : ℝ) by norm_num,
      NNReal.rpow_natCast, ← one_div, complement]
  change (((39533 : ℝ≥0) / 58125) ^ (128 : ℕ)) ^ (4531 : ℝ) ≤ _
  rw [show (4531 : ℝ) = ((4531 : ℕ) : ℝ) by norm_num, NNReal.rpow_natCast, ← pow_mul,
      div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hp := Nat.cast_le (α := ℝ≥0) |>.mpr finePower
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat] at hp
  exact hp

theorem centibitScore :
    (1 - claimedRadius num den) ^ IRSProfile.repetitions ≤ claimedError 7118 := by
  refine fineScore.trans ?_
  unfold claimedError
  exact NNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

end
end RadiusInterval

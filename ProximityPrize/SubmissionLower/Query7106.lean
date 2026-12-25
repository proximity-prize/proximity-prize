import ProximityPrize.Benchmark.TargetLower

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Koala7106
open ProximityPrize.Benchmark
open scoped NNReal
noncomputable section

def radius : ℝ≥0 := claimedRadius 176 551

theorem admissible : claimedRadius 176 551 ∈ Set.Ioo (0 : ℝ≥0) IRSProfile.minRelativeDistance := by
  constructor <;> norm_num [claimedRadius, IRSProfile.minRelativeDistance]

theorem errors : ⌊radius * 262144⌋₊ = 83733 := by
  rw [Nat.floor_eq_iff zero_le]
  norm_num [radius, claimedRadius]
  rw [le_div_iff₀ (by positivity)]
  norm_num

theorem threshold {s : ℕ} (h : 262144 * (1 - (radius : ℝ)) ≤ s) : 178411 ≤ s := by
  have strict : (178410 : ℝ) < 262144 * (1 - (radius : ℝ)) := by
    norm_num [radius, claimedRadius]
  exact (show 178410 < s by exact_mod_cast strict.trans_le h)

theorem power : (375 : ℕ) ^ 12800 * 2 ^ 7106 ≤ 551 ^ 12800 := by decide +kernel

theorem query_score : (1 - radius) ^ IRSProfile.repetitions ≤ claimedError 7106 := by
  have small : radius ≤ 1 := by
    unfold radius claimedRadius
    exact (div_le_one (by positivity)).mpr (by norm_num)
  have diff : 1 - radius = (375 : ℝ≥0) / 551 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub small]
    norm_num [radius, claimedRadius]
  have h : (0 : ℝ) < ((100 : ℕ) : ℝ) := by norm_num
  apply (NNReal.rpow_le_rpow_iff h).mp
  rw [claimedError, ← NNReal.rpow_mul, neg_mul, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num),
      NNReal.rpow_neg, NNReal.rpow_natCast, ← one_div, diff]
  change (((375 : ℝ≥0) / 551) ^ (128 : ℕ)) ^ (100 : ℝ) ≤ _
  rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, NNReal.rpow_natCast, ← pow_mul,
      div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hp := Nat.cast_le (α := ℝ≥0) |>.mpr power
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat] at hp
  exact hp

theorem from_reduction
    (h : ToyProblem.Impl.IRS.certifiedGammaError IRSProfile.totalDimension
      IRSProfile.interleaving IRSProfile.domain radius ≤ reductionTarget) :
    ProtocolClaim 7106 176 551 := ⟨admissible, h, query_score⟩
end
end Koala7106

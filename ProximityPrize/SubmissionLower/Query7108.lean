-- Query7109
import ProximityPrize.Benchmark.TargetLower
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Koala7112
open ProximityPrize.Benchmark
open scoped NNReal
noncomputable section

def radius : ℝ≥0 := claimedRadius 827 2587

theorem admissible : claimedRadius 827 2587 ∈ Set.Ioo (0 : ℝ≥0) IRSProfile.minRelativeDistance := by
  constructor <;> norm_num [claimedRadius, IRSProfile.minRelativeDistance]

theorem errors : ⌊radius * 262144⌋₊ = 83800 := by
  rw [Nat.floor_eq_iff zero_le]
  norm_num [radius, claimedRadius]
  rw [le_div_iff₀ (by positivity)]
  norm_num

theorem threshold {s : ℕ} (h : 262144 * (1 - (radius : ℝ)) ≤ s) : 178344 ≤ s := by
  have strict : (178343 : ℝ) < 262144 * (1 - (radius : ℝ)) := by
    norm_num [radius, claimedRadius]
  exact (show 178343 < s by exact_mod_cast strict.trans_le h)

theorem power : (1760 : ℕ) ^ 12800 * 2 ^ 7113 ≤ 2587 ^ 12800 := by decide +kernel

theorem query_score : (1 - radius) ^ IRSProfile.repetitions ≤ claimedError 7113 := by
  have small : radius ≤ 1 := by
    unfold radius claimedRadius
    exact (div_le_one (by positivity)).mpr (by norm_num)
  have diff : 1 - radius = (1760 : ℝ≥0) / 2587 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub small]
    norm_num [radius, claimedRadius]
  have h : (0 : ℝ) < ((100 : ℕ) : ℝ) := by norm_num
  apply (NNReal.rpow_le_rpow_iff h).mp
  rw [claimedError, ← NNReal.rpow_mul, neg_mul, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num),
      NNReal.rpow_neg, NNReal.rpow_natCast, ← one_div, diff]
  change (((1760 : ℝ≥0) / 2587) ^ (128 : ℕ)) ^ (100 : ℝ) ≤ _
  rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, NNReal.rpow_natCast, ← pow_mul,
      div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hp := Nat.cast_le (α := ℝ≥0) |>.mpr power
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat] at hp
  exact hp

theorem from_reduction
    (h : ToyProblem.Impl.IRS.certifiedGammaError IRSProfile.totalDimension
      IRSProfile.interleaving IRSProfile.domain radius ≤ reductionTarget) :
    ProtocolClaim 7113 827 2587 := ⟨admissible, h, query_score⟩
end
end Koala7112

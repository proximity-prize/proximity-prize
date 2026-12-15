-- Adapted from Protocol6978.lean at 26c6d07. The reduction is a separate obligation.
import ProximityPrize.Benchmark.TargetLower

set_option Elab.async false
set_option autoImplicit false

namespace Koala6980.Protocol
open ProximityPrize.Benchmark
open scoped NNReal

noncomputable section
abbrev I := IRSProfile.Index
abbrev A : ℕ := 179633
def queryRadius : ℝ≥0 := claimedRadius 305 969
def radius : ℝ := queryRadius
abbrev countBudget : ℕ := 274980728111395087

theorem threshold {s : ℕ} (h : (Fintype.card I : ℝ) * (1 - radius) ≤ s) : A ≤ s := by
  rw [IRSProfile.card_index] at h
  have strict : (179632 : ℝ) < 262144 * (1 - radius) := by
    norm_num [radius, queryRadius, claimedRadius]
  exact (show 179632 < s by exact_mod_cast strict.trans_le h)

theorem first_cell : ⌊queryRadius * 262144⌋₊ = 82511 := by
  rw [Nat.floor_eq_iff zero_le]
  norm_num [queryRadius, claimedRadius]
  rw [le_div_iff₀ (by positivity)]
  norm_num

private theorem of_cross_power {x : ℝ≥0} {a d : ℕ} (hd : 0 < d)
    (h : x ^ d * 2 ^ a ≤ 1) : x ≤ (2 : ℝ≥0) ^ (-(a : ℝ) / d) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  apply (NNReal.rpow_le_rpow_iff hd').mp
  rw [← NNReal.rpow_mul, div_mul_cancel₀ _ hd'.ne', NNReal.rpow_natCast,
    NNReal.rpow_neg, NNReal.rpow_natCast, ← one_div]
  exact (le_div_iff₀ (by positivity)).mpr h

theorem query_score : (1 - queryRadius) ^ IRSProfile.repetitions ≤ claimedError 6980 := by
  let x : ℝ≥0 := (1 - queryRadius) ^ 128
  have small : queryRadius ≤ 1 := by
    unfold queryRadius claimedRadius
    exact (div_le_one (by positivity)).mpr (by norm_num)
  have diff : 1 - queryRadius = (664 : ℝ≥0) / 969 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub small]
    norm_num [queryRadius, claimedRadius]
  have upper : x * 2 ^ 69 ≤ (574303 : ℝ≥0) / 1000000 := by
    dsimp only [x]
    rw [diff, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show (664 : ℕ)^128 * 2^69 * 1000000 ≤ 574303 * 969^128 by decide +kernel)
  change x ≤ (2 : ℝ≥0) ^ (-((6980 : ℝ)/100))
  rw [← neg_div]
  apply of_cross_power (a := 6980) (d := 100) (by decide)
  calc
    x^100 * 2^6980 = (x*2^69)^100 * 2^80 := by
      rw [mul_pow, mul_assoc, ← pow_mul (2 : ℝ≥0), ← pow_add]
    _ ≤ ((574303 : ℝ≥0)/1000000)^100 * 2^80 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left' upper _) (by positivity)
    _ ≤ 1 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
      exact_mod_cast (show (574303 : ℕ)^100 * 2^80 ≤ 1000000^100 by decide +kernel)


/-- The small cross-power comparison brackets the critical agreement cell. -/
theorem cell_bracket :
    179632^640 * 2^349 < (262144 : ℕ)^640 ∧
    (262144 : ℕ)^640 < 179633^640 * 2^349 := by
  decide +kernel

#print axioms cell_bracket

theorem valid_radius :
    queryRadius ∈ Set.Ioo (0 : ℝ≥0) IRSProfile.minRelativeDistance := by
  constructor <;> norm_num [queryRadius, claimedRadius, IRSProfile.minRelativeDistance]

theorem budget_floor :
    countBudget * 2^128 ≤ 2130706433^6 ∧ 2130706433^6 < (countBudget+1) * 2^128 := by
  decide +kernel

theorem allocations :
    102383026934613 + 274878345084460474 = countBudget ∧
    75000000000000 + 274905728111395087 = countBudget := by
  decide +kernel

theorem claim_of_reduction
    (bound : ToyProblem.Impl.IRS.certifiedGammaError IRSProfile.totalDimension
        IRSProfile.interleaving IRSProfile.domain queryRadius ≤ reductionTarget) :
    ProtocolClaim 6980 305 969 :=
  ⟨valid_radius, bound, query_score⟩

#print axioms first_cell
#print axioms threshold
#print axioms budget_floor
#print axioms allocations
#print axioms claim_of_reduction

end
end Koala6980.Protocol

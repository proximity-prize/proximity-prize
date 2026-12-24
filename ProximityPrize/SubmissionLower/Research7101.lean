import ProximityPrize.SubmissionLower.Cases7101
import ProximityPrize.SubmissionLower.Terminal7101
import ProximityPrize.SubmissionLower.ChordJet7101
import ProximityPrize.SubmissionLower.Scalar7101
import ProximityPrize.SubmissionLower.Reduction7101
import ProximityPrize.SubmissionLower.Query7102
import ProximityPrize.SubmissionLower.Jets7101
import ProximityPrize.SubmissionLower.Tarn7101
import ProximityPrize.SubmissionLower.Plan1080_0
import ProximityPrize.SubmissionLower.Plan880_0
import ProximityPrize.SubmissionLower.Plan880_10
import ProximityPrize.SubmissionLower.Plan880_2
import ProximityPrize.SubmissionLower.Plan880_3
import ProximityPrize.SubmissionLower.Plan880_5
import ProximityPrize.SubmissionLower.Plan880_6
import ProximityPrize.SubmissionLower.Plan880_7
import ProximityPrize.SubmissionLower.Plan880_8
import ProximityPrize.SubmissionLower.Plan880_9

/- This is a research entry point. The numerical certificates are independently
   checked. The scalar and chord bounds below remain hypotheses. -/
namespace Koala7101
open ProximityPrize.Benchmark Koala73.Slices.Orbit
theorem conditional_claim
    (hl : CJ0.ScalarList 178460 88802302445381818)
    (hc : Hemlock7101.Exclusion) : ProtocolClaim 7101 566 1773 :=
  Hemlock7101.reduction hl hc

theorem claim_of_exclusions
    (hs : Protocol.ScalarExclusion)
    (hc : Hemlock7101.WithJets) : ProtocolClaim 7101 566 1773 :=
  conditional_claim (Protocol.scalar_of_exclusion hs) (Hemlock7101.drop_jets hc)
end Koala7101

/- The continuous price bound from High002 and High020, with the new cap. -/
namespace Radial7101
def reciprocal (z : ℚ) : ℚ :=
  let e := max 0 (1-z/274860000)
  min (10/89) (e^2/(4001/1000*(1+e)))
theorem reciprocal_anti {u v : ℚ} (huv : u ≤ v) : reciprocal v ≤ reciprocal u := by
  let f := max 0 (1-u/274860000)
  let e := max 0 (1-v/274860000)
  have he : 0 ≤ e := le_max_left _ _
  have hef : e ≤ f := max_le_max le_rfl (by linarith only [huv])
  have hf := he.trans hef
  apply min_le_min le_rfl
  change e^2/(4001/1000*(1+e)) ≤ f^2/(4001/1000*(1+f))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [sq_le_sq' (show -f ≤ e by linarith only [he,hf]) hef,
    mul_le_mul_of_nonneg_right hef (mul_nonneg he hf)]
theorem price_ceiling {P : Phase} {D : ℚ} (hL : P.L ≤ 72718) (hd : D ≤ 3252) :
    D ≤ 800000*reciprocal (P.L*D) := by
  have hl : (P.L:ℚ) ≤ 72718 := by exact_mod_cast hL
  have hx := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg P.L)
  have hr := reciprocal_anti (v:=72718*3252) (by linarith only [hl,hx] : P.L*D ≤ _)
  apply hd.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℚ) ≤ 800000))
  norm_num [reciprocal]

theorem both_prices : phase941.L ≤ 72718 ∧ phase1155.L ≤ 72718 := by decide
end Radial7101

namespace Koala7101
open ProximityPrize.Benchmark Koala73.Slices.Orbit.Hemlock7101
theorem claim_of_counts (scalar : Protocol.ScalarExclusion)
    (small : RangeBound 1 940 Near)
    (middle : Range 941 1154) (high : Range 1155 5310)
    (terminal : Range 5311 11219) : ProtocolClaim 7101 566 1773 :=
  claim_of_exclusions scalar (by_ranges small middle high terminal)
end Koala7101

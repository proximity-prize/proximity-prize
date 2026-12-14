import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.Z6969MomFast
import ProximityPrize.SubmissionLower.Z6969Pack0642
import ProximityPrize.SubmissionLower.W88Z6969Pack0590
import ProximityPrize.SubmissionLower.R6966ProofHelperWeightCap
import ProximityPrize.SubmissionLower.Z6969Pack0558
import ProximityPrize.SubmissionLower.W88Z6969Pack0560
import ProximityPrize.SubmissionLower.W88Z6969Pack0559
import ProximityPrize.SubmissionLower.Z6969FastHist
import ProximityPrize.SubmissionLower.W88Z6969FastPrice
import ProximityPrize.SubmissionLower.W88Z6969Pack0589

namespace Middle88
open _root_.Research6969 _root_.Research6966
open _root_.Lower6960

set_option Elab.async false


set_option Elab.async false

section Merged_Z6969FastCeil
set_option Elab.async false
set_option autoImplicit false

namespace Research6969.JointRouted

theorem ordWeight_eq (d r : ℕ) (hd : d < 179613) :
    ordWeight d r =
      (((2 * 262144 * d * r * (179613 - d) + (262144 - d) * 179613 : ℕ)) + 179613 * (179613 - d) - 1) /
        (179613 * (179613 - d)) + 4 := by
  unfold ordWeight
  rw [show Fintype.card K1.I = 262144 from Fintype.card_fin (2^18)]
  unfold Research6969.MarkedAdaptive.price
  have hy : ((179613 - d : ℕ) : ℚ) ≠ 0 := by
    have : 0 < 179613 - d := by omega
    exact_mod_cast this.ne'
  have : (2 * ((262144 : ℕ) : ℚ) * d / (179613 : ℕ) * r + ((262144 - d : ℕ) : ℚ) / ((179613 - d : ℕ) : ℚ)) =
      ((2 * 262144 * d * r * (179613 - d) + (262144 - d) * 179613 : ℕ) : ℚ) / ((179613 * (179613 - d) : ℕ) : ℚ) := by
    push_cast
    field_simp
    ring
  have hpos : 0 < 179613 * (179613 - d) := Nat.mul_pos (by norm_num) (by omega)
  rw [this, natCeil_div _ _ hpos]

end Research6969.JointRouted

namespace Lower6960.Prefix6969Early
open Research6969

/-- `Exit.extra` with the two ceiling weights in closed Nat form.  Rewriting by this
lemma (instead of unfolding `Exit.extra` and letting the kernel evaluate `Nat.ceil` over
`Fintype.card K1.I`) avoids a 14 s kernel evaluation per use. -/
theorem extra_eq (x : Exit) (band : Prefix6969Main.Band) (rp : Prefix6969Rescue.EarlyPrice)
    (hd : 131071 + band.last < 179613) :
    x.extra band rp =
      if x.marked then
        (JointLedger.coefficient x.rDegree - rp.credit 1) * x.rWidth + 2 * x.rDegree ^ 2
      else
        (((2 * 262144 * (131071 + band.last) * rp.seed + 179613 - 1) / 179613 + 4) ^ 2 - rp.credit 0) * x.rDegree +
          (2 * ((2 * 262144 * (131071 + band.last) * rp.seed + 179613 - 1) / 179613 + 4) *
              ((((2 * 262144 * (131071 + band.last) * (rp.degree - 1) * (179613 - (131071 + band.last)) +
                  (262144 - (131071 + band.last)) * 179613 : ℕ)) + 179613 * (179613 - (131071 + band.last)) - 1) /
                (179613 * (179613 - (131071 + band.last))) + 4) - rp.credit 1) * x.rWidth := by
  unfold Exit.extra
  dsimp only
  rw [JointRouted.seedWeight_eq, JointRouted.ordWeight_eq _ _ hd]

end Lower6960.Prefix6969Early

end Merged_Z6969FastCeil

end Middle88

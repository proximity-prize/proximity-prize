import ProximityPrize.SubmissionLower.Cover6984
import ProximityPrize.SubmissionLower.MidLink6984
import ProximityPrize.SubmissionLower.Band78A1_Count

/-!
Join the low and far windows to the two middle estimates.
The middle bridge retains the actual height of the anchored model.
Based on gunjoh001's PR 814 lower construction and its credited ancestry.
-/
set_option autoImplicit false
namespace Koala6984.Closing
open ProximityPrize.Benchmark

theorem band_6984 : Middle.Window34007 2400 2500 274788260000000000 := by
  intro u D M Γ F lo hi
  exact Koala6978.Band78A1.count_window M Γ F lo hi

theorem protocol_6984 : ProtocolClaim 6984 319 1013 :=
  protocol_of_mid (Middle.midBound_of_band band_6984 (by decide))

theorem reduction_6984 :
    ToyProblem.Impl.IRS.certifiedGammaError IRSProfile.totalDimension
      IRSProfile.interleaving IRSProfile.domain (claimedRadius 319 1013) ≤ reductionTarget :=
  protocol_6984.reduction

theorem power_6984 :
    (1 - claimedRadius 319 1013) ^ (128 : ℕ) ≤ claimedError 6984 :=
  protocol_6984.score

#print axioms protocol_6984
#print axioms reduction_6984
#print axioms power_6984

end Koala6984.Closing


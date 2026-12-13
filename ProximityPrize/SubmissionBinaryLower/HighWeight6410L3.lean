import ProximityPrize.SubmissionBinaryLower.HighWeight6410L2

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace ProximityPrize.SubmissionBinaryLower.B6410HighWeight

open B6401ContactKerD B6402LocalMoments

theorem local_19999_1569 : rankKerD 19999 1569=603780291905 ∧ localMoment 19999 1569=8369687929744855 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6410HighWeight

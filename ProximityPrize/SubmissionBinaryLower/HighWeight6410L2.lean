import ProximityPrize.SubmissionBinaryLower.HighWeight6410L1

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace ProximityPrize.SubmissionBinaryLower.B6410HighWeight

open B6401ContactKerD B6402LocalMoments

theorem local_20000_1569 : rankKerD 20000 1569=603841840240 ∧ localMoment 20000 1569=8370943468196520 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6410HighWeight

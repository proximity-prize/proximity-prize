import ProximityPrize.SubmissionBinaryLower.HighWeight6410L3

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace ProximityPrize.SubmissionBinaryLower.B6410HighWeight

open B6401ContactKerD B6402LocalMoments

theorem local_19998_1569 : rankKerD 19998 1569=603718746709 ∧ localMoment 19998 1569=8368432516846912 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6410HighWeight

import ProximityPrize.SubmissionBinaryLower.HighWeight6410L4

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace ProximityPrize.SubmissionBinaryLower.B6410HighWeight

open B6401ContactKerD B6402LocalMoments

theorem local_20190_1570 : rankKerD 20190 1570=615970170700 ∧ localMoment 20190 1570=8617268694155480 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6410HighWeight

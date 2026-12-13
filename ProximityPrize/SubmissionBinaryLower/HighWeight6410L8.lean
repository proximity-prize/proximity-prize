import ProximityPrize.SubmissionBinaryLower.HighWeight6410L7

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace ProximityPrize.SubmissionBinaryLower.B6410HighWeight

open B6401ContactKerD B6402LocalMoments

theorem local_27897_1569 : rankKerD 27897 1569=1187779550902 ∧ localMoment 27897 1569=22716846627930113 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6410HighWeight

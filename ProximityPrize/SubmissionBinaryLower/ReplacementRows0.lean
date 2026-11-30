import ProximityPrize.SubmissionBinaryLower.Live6402_40
import ProximityPrize.SubmissionBinaryLower.BucketBudget
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6402BucketBudget B6402GridRouting Native6402Grid
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace Binary6402Dispatch
open Binary6402Live Binary6402Cover
theorem L4_1 : Replacement (key 4) 1 := replaced _ _ boxes_4 profile_4 bank4_1
theorem L4_2 : Replacement (key 4) 2 := replaced _ _ boxes_4 profile_4 bank4_2
theorem L5_1 : Replacement (key 5) 1 := replaced _ _ boxes_5 profile_5 bank5_1
theorem L5_2 : Replacement (key 5) 2 := replaced _ _ boxes_5 profile_5 bank5_2
theorem L9_1 : Replacement (key 9) 1 := replaced _ _ boxes_4 profile_9 bank9_1
theorem L9_2 : Replacement (key 9) 2 := replaced _ _ boxes_4 profile_9 bank9_2
theorem L10_1 : Replacement (key 10) 1 := replaced _ _ boxes_5 profile_10 bank10_1
theorem L10_2 : Replacement (key 10) 2 := replaced _ _ boxes_5 profile_10 bank10_2
theorem L14_1 : Replacement (key 14) 1 := replaced _ _ boxes_14 profile_14 bank14_1
theorem L14_2 : Replacement (key 14) 2 := replaced _ _ boxes_14 profile_14 bank14_2
theorem L15_1 : Replacement (key 15) 1 := replaced _ _ boxes_5 profile_15 bank15_1
theorem L15_2 : Replacement (key 15) 2 := replaced _ _ boxes_5 profile_15 bank15_2
theorem L19_1 : Replacement (key 19) 1 := replaced _ _ boxes_14 profile_19 bank19_1
theorem L19_2 : Replacement (key 19) 2 := replaced _ _ boxes_14 profile_19 bank19_2
theorem L20_1 : Replacement (key 20) 1 := replaced _ _ boxes_5 profile_20 bank20_1
theorem L20_2 : Replacement (key 20) 2 := replaced _ _ boxes_5 profile_20 bank20_2
theorem L24_1 : Replacement (key 24) 1 := replaced _ _ boxes_4 profile_24 bank24_1
theorem L24_2 : Replacement (key 24) 2 := replaced _ _ boxes_4 profile_24 bank24_2
theorem L25_1 : Replacement (key 25) 1 := replaced _ _ boxes_5 profile_25 bank25_1
theorem L25_2 : Replacement (key 25) 2 := replaced _ _ boxes_5 profile_25 bank25_2
end Binary6402Dispatch

import ProximityPrize.SubmissionLower.DuoPair

set_option maxRecDepth 24000
set_option maxHeartbeats 30000000
namespace Duo
theorem p0 : paired 16 30 9 3 0 0 0 1073 := by unfold paired budget; decide +kernel
theorem p1 : paired 16 17 12 1 0 0 0 1161 := by unfold paired budget; decide +kernel
theorem p2 : paired 17 32 9 1 0 0 0 1007 := by unfold paired budget; decide +kernel
theorem p3 : paired 271 81 27 1 5 6 1 615 := by unfold paired budget; decide +kernel
theorem p4 : paired 15 48 6 1 0 0 0 670 := by unfold paired budget; decide +kernel
theorem p5 : paired 276 63 27 1 6 7 1 616 := by unfold paired budget; decide +kernel
theorem p6 : paired 275 66 36 1 11 5 1 567 := by unfold paired budget; decide +kernel
theorem p7 : paired 281 40 18 1 12 8 1 719 := by unfold paired budget; decide +kernel
theorem p8 : paired 279 33 18 1 6 9 1 691 := by unfold paired budget; decide +kernel
theorem p9 : paired 282 142 24 1 34 6 1 398 := by unfold paired budget; decide +kernel
end Duo

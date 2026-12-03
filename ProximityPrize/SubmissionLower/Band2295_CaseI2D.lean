import ProximityPrize.SubmissionLower.Band2295_CaseI2Fast

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000

namespace Koala6971.Band2295.CaseI2Verify
open Koala6971.Band2295.CaseI2Fast

theorem p5_hm_0_ok : checkHmaskFast [1, 2, 4, 8, 16] 0 = true := by decide +kernel
theorem p5_hm_1_ok : checkHmaskFast [1, 2, 4, 8, 16] 1 = true := by decide +kernel
theorem p5_hm_2_ok : checkHmaskFast [1, 2, 4, 8, 16] 2 = true := by decide +kernel
theorem p5_hm_3_ok : checkHmaskFast [1, 2, 4, 8, 16] 3 = true := by decide +kernel
theorem p5_hm_4_ok : checkHmaskFast [1, 2, 4, 8, 16] 4 = true := by decide +kernel
theorem p5_hm_5_ok : checkHmaskFast [1, 2, 4, 8, 16] 5 = true := by decide +kernel
theorem p5_hm_6_ok : checkHmaskFast [1, 2, 4, 8, 16] 6 = true := by decide +kernel
theorem p5_hm_7_ok : checkHmaskFast [1, 2, 4, 8, 16] 7 = true := by decide +kernel
theorem p5_hm_8_ok : checkHmaskFast [1, 2, 4, 8, 16] 8 = true := by decide +kernel
theorem p5_hm_9_ok : checkHmaskFast [1, 2, 4, 8, 16] 9 = true := by decide +kernel
theorem p5_hm_10_ok : checkHmaskFast [1, 2, 4, 8, 16] 10 = true := by decide +kernel
theorem p5_hm_11_ok : checkHmaskFast [1, 2, 4, 8, 16] 11 = true := by decide +kernel
theorem p5_hm_12_ok : checkHmaskFast [1, 2, 4, 8, 16] 12 = true := by decide +kernel
theorem p5_hm_13_ok : checkHmaskFast [1, 2, 4, 8, 16] 13 = true := by decide +kernel
theorem p5_hm_14_ok : checkHmaskFast [1, 2, 4, 8, 16] 14 = true := by decide +kernel
theorem p5_hm_15_ok : checkHmaskFast [1, 2, 4, 8, 16] 15 = true := by decide +kernel

end Koala6971.Band2295.CaseI2Verify

import ProximityPrize.SubmissionLower.Band74U_CaseI2Cert

namespace Band74U

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 200000000
set_option maxRecDepth 60000

namespace Koala6974.Band74U.RescueTables

theorem partI2_6_h7_d0_4_ok : checkPartI2CertRangeD [4, 8, 16] 7 0 4 [] = true := by decide +kernel
theorem partI2_9_ok : checkPartI2Cert [2, 8] [] = true := by decide +kernel
theorem partI2_17_ok : checkPartI2Cert [6, 24] [] = true := by decide +kernel
theorem partI2_26_ok : checkPartI2Cert [10, 4, 16] [] = true := by decide +kernel
theorem partI2_28_ok : checkPartI2Cert [18, 12] [] = true := by decide +kernel
theorem partI2_35_h7_d7_16_ok : checkPartI2CertRangeD [2, 4, 8, 16] 7 7 16 [] = true := by decide +kernel
theorem partI2_46_ok : checkPartI2Cert [5, 24] [] = true := by decide +kernel
theorem partI2_55_ok : checkPartI2Cert [9, 4, 16] [] = true := by decide +kernel
theorem partI2_58_ok : checkPartI2Cert [1, 28] [] = true := by decide +kernel
theorem partI2_60_h7_d0_7_ok : checkPartI2CertRangeD [1, 4, 8] 7 0 7 [(.E [0,0,0,0]), (.E [0,0,0,0]), (.E [0,0,0,0]), (.E [0,0,0,0]), (.E [0,0,0,0]), (.E [0,0,0,0])] = true := by decide +kernel
theorem partI2_64_h7_d7_w3_4_ok : checkPartI2CertRangeDW [1, 4, 8, 16] 7 7 3 4 [(.E [0,0,0,0,0,0,0,0,0])] = true := by decide +kernel
theorem partI2_64_h15_d11_15_ok : checkPartI2CertRangeD [1, 4, 8, 16] 15 11 15 [(.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0])] = true := by decide +kernel
theorem partI2_65_ok : checkPartI2Cert [3, 16] [] = true := by decide +kernel
theorem partI2_74_ok : checkPartI2Cert [23, 8] [] = true := by decide +kernel
theorem partI2_85_ok : checkPartI2Cert [3, 12] [] = true := by decide +kernel
theorem partI2_90_ok : checkPartI2Cert [19, 4, 8] [] = true := by decide +kernel
theorem partI2_100_ok : checkPartI2Cert [9, 18] [] = true := by decide +kernel
theorem partI2_109_ok : checkPartI2Cert [1, 2, 24] [] = true := by decide +kernel
theorem partI2_114_ok : checkPartI2Cert [5, 2, 16] [] = true := by decide +kernel
theorem partI2_116_ok : checkPartI2Cert [29, 2] [] = true := by decide +kernel
theorem partI2_117_ok : checkPartI2Cert [13, 18] [] = true := by decide +kernel
theorem partI2_133_ok : checkPartI2Cert [25, 6] [] = true := by decide +kernel
theorem partI2_138_ok : checkPartI2Cert [1, 30] [(.S 1 167772224 (.L 0) (.S 0 24 (.S 1 84 (.L 0) (.S 1 2047 (.S 1 31 (.S 1 3 (.L 2) (.S 1 1 (.L 0) (.L 2))) (.S 1 7 (.L 2) (.L 0))) (.L 0))) (.S 1 84 (.L 0) (.S 1 2047 (.S 1 31 (.S 1 3 (.L 2) (.S 1 1 (.L 0) (.L 2))) (.S 0 4 (.S 1 7 (.L 2) (.L 0)) (.S 1 7 (.L 2) (.L 0)))) (.L 0))))), (.S 1 268026104 (.L 0) (.S 0 224 (.S 1 4 (.L 0) (.S 1 31 (.L 2) (.L 0))) (.S 1 4 (.L 0) (.S 1 31 (.L 2) (.L 1))))), (.S 1 148 (.L 0) (.S 1 4095 (.S 1 63 (.S 1 7 (.S 1 1 (.L 2) (.L 32)) (.S 1 1 (.L 0) (.S 1 1 (.L 0) (.L 2)))) (.S 1 7 (.L 34) (.L 0))) (.L 0)))] = true := by decide +kernel
theorem partI2_140_ok : checkPartI2Cert [1, 6, 8] [] = true := by decide +kernel
theorem partI2_152_ok : checkPartI2Cert [9, 18, 4] [] = true := by decide +kernel
theorem partI2_165_h0_13_ok : checkPartI2CertRange [1, 2, 4, 8] 0 13 [] = true := by decide +kernel
theorem partI2_169_h15_d0_7_ok : checkPartI2CertRangeD [1, 2, 4, 24] 15 0 7 [(.S 0 847480807 (.E [2,0,0,2]) (.S 2 310609895 (.E [0,0,0,2]) (.E [0,0,0,0,0,0,0,0,0]))), (.E [1,0,0,1])] = true := by decide +kernel
theorem partI2_170_h28_d13_32_ok : checkPartI2CertRangeD [1, 2, 4, 8, 16] 28 13 32 [] = true := by decide +kernel
theorem partI2_170_h29_d13_28_ok : checkPartI2CertRangeD [1, 2, 4, 8, 16] 29 13 28 [] = true := by decide +kernel
theorem partI2_170_h29_d28_29_ok : checkPartI2CertRangeD [1, 2, 4, 8, 16] 29 28 29 [] = true := by decide +kernel
theorem partI2_170_h30_d12_28_ok : checkPartI2CertRangeD [1, 2, 4, 8, 16] 30 12 28 [] = true := by decide +kernel

end Koala6974.Band74U.RescueTables

end Band74U

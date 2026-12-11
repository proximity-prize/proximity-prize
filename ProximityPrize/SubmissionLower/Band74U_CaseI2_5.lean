import ProximityPrize.SubmissionLower.Band74U_CaseI2Cert

namespace Band74U

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 200000000
set_option maxRecDepth 60000

namespace Koala6974.Band74U.RescueTables

theorem partI2_6_h3_5_ok : checkPartI2CertRange [4, 8, 16] 3 5 [] = true := by decide +kernel
theorem partI2_7_ok : checkPartI2Cert [2, 16] [] = true := by decide +kernel
theorem partI2_12_ok : checkPartI2Cert [2, 8, 16] [] = true := by decide +kernel
theorem partI2_14_ok : checkPartI2Cert [14, 16] [] = true := by decide +kernel
theorem partI2_23_ok : checkPartI2Cert [10, 4] [] = true := by decide +kernel
theorem partI2_35_h14_d14_16_ok : checkPartI2CertRangeD [2, 4, 8, 16] 14 14 16 [] = true := by decide +kernel
theorem partI2_35_h15_d0_14_ok : checkPartI2CertRangeD [2, 4, 8, 16] 15 0 14 [] = true := by decide +kernel
theorem partI2_40_ok : checkPartI2Cert [1, 24] [] = true := by decide +kernel
theorem partI2_42_ok : checkPartI2Cert [5, 16] [] = true := by decide +kernel
theorem partI2_51_ok : checkPartI2Cert [1, 4, 16] [] = true := by decide +kernel
theorem partI2_53_ok : checkPartI2Cert [25, 4] [] = true := by decide +kernel
theorem partI2_59_ok : checkPartI2Cert [1, 12, 16] [] = true := by decide +kernel
theorem partI2_63_ok : checkPartI2Cert [1, 4, 24] [(.S 0 847480807 (.E [0,0,0,0]) (.S 1 310609895 (.E [0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))), (.S 0 847480807 (.S 1 310609895 (.S 2 72 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 72 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 1 310609895 (.S 2 72 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 72 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))))] = true := by decide +kernel
theorem partI2_64_h7_d7_w0_1_ok : checkPartI2CertRangeDW [1, 4, 8, 16] 7 7 0 1 [(.E [0,0,0,0,0,0,0,0,0])] = true := by decide +kernel
theorem partI2_69_ok : checkPartI2Cert [3, 24] [] = true := by decide +kernel
theorem partI2_70_ok : checkPartI2Cert [3, 8, 16] [] = true := by decide +kernel
theorem partI2_79_ok : checkPartI2Cert [3, 20] [] = true := by decide +kernel
theorem partI2_95_ok : checkPartI2Cert [17, 2] [] = true := by decide +kernel
theorem partI2_101_ok : checkPartI2Cert [9, 2, 16] [] = true := by decide +kernel
theorem partI2_110_ok : checkPartI2Cert [1, 2, 8, 16] [] = true := by decide +kernel
theorem partI2_111_ok : checkPartI2Cert [5, 2] [] = true := by decide +kernel
theorem partI2_124_ok : checkPartI2Cert [21, 2, 8] [] = true := by decide +kernel
theorem partI2_128_ok : checkPartI2Cert [1, 6] [] = true := by decide +kernel
theorem partI2_145_ok : checkPartI2Cert [1, 2, 4] [] = true := by decide +kernel
theorem partI2_154_ok : checkPartI2Cert [9, 2, 4, 16] [] = true := by decide +kernel
theorem partI2_156_ok : checkPartI2Cert [17, 10, 4] [] = true := by decide +kernel
theorem partI2_165_h13_d0_13_ok : checkPartI2CertRangeD [1, 2, 4, 8] 13 0 13 [] = true := by decide +kernel
theorem partI2_165_h13_d13_16_ok : checkPartI2CertRangeD [1, 2, 4, 8] 13 13 16 [] = true := by decide +kernel
theorem partI2_170_h15_d15_w0_1_ok : checkPartI2CertRangeDW [1, 2, 4, 8, 16] 15 15 0 1 [] = true := by decide +kernel
theorem partI2_170_h29_d0_9_ok : checkPartI2CertRangeD [1, 2, 4, 8, 16] 29 0 9 [] = true := by decide +kernel
theorem partI2_170_h29_d29_32_ok : checkPartI2CertRangeD [1, 2, 4, 8, 16] 29 29 32 [] = true := by decide +kernel
theorem partI2_170_h31_d7_12_ok : checkPartI2CertRangeD [1, 2, 4, 8, 16] 31 7 12 [(.E [0,0,0,0,0,0,0,0,0]), (.E [2,2,2,2]), (.E [0,0,0,0,0,0,0,0,0])] = true := by decide +kernel

end Koala6974.Band74U.RescueTables

end Band74U

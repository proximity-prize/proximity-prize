import ProximityPrize.SubmissionLower.Band73_CaseI2Cert

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 200000000
set_option maxRecDepth 60000

namespace Koala6972.Band2283.RescueTables

theorem partI2_22_ok : checkPartI2Cert [2, 4, 16] [] = true := by decide +kernel
theorem partI2_27_ok : checkPartI2Cert [2, 12] [] = true := by decide +kernel
theorem partI2_29_ok : checkPartI2Cert [2, 28] [] = true := by decide +kernel
theorem partI2_35_h7_d0_7_ok : checkPartI2CertRangeD [2, 4, 8, 16] 7 0 7 [] = true := by decide +kernel
theorem partI2_45_ok : checkPartI2Cert [21, 8] [] = true := by decide +kernel
theorem partI2_48_ok : checkPartI2Cert [1, 4] [] = true := by decide +kernel
theorem partI2_57_ok : checkPartI2Cert [17, 12] [] = true := by decide +kernel
theorem partI2_62_ok : checkPartI2Cert [1, 20, 8] [] = true := by decide +kernel
theorem partI2_64_h0_6_ok : checkPartI2CertRange [1, 4, 8, 16] 0 6 [] = true := by decide +kernel
theorem partI2_64_h6_d6_16_ok : checkPartI2CertRangeD [1, 4, 8, 16] 6 6 16 [] = true := by decide +kernel
theorem partI2_64_h14_d6_10_ok : checkPartI2CertRangeD [1, 4, 8, 16] 14 6 10 [] = true := by decide +kernel
theorem partI2_64_h15_d15_16_ok : checkPartI2CertRangeD [1, 4, 8, 16] 15 15 16 [(.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])] = true := by decide +kernel
theorem partI2_73_ok : checkPartI2Cert [7, 8] [] = true := by decide +kernel
theorem partI2_76_ok : checkPartI2Cert [7, 8, 16] [] = true := by decide +kernel
theorem partI2_83_ok : checkPartI2Cert [11, 20] [] = true := by decide +kernel
theorem partI2_99_ok : checkPartI2Cert [25, 2] [] = true := by decide +kernel
theorem partI2_105_ok : checkPartI2Cert [1, 10, 16] [] = true := by decide +kernel
theorem partI2_115_ok : checkPartI2Cert [13, 2] [] = true := by decide +kernel
theorem partI2_125_ok : checkPartI2Cert [5, 18, 8] [] = true := by decide +kernel
theorem partI2_132_ok : checkPartI2Cert [9, 6] [] = true := by decide +kernel
theorem partI2_144_ok : checkPartI2Cert [1, 6, 8, 16] [] = true := by decide +kernel
theorem partI2_146_ok : checkPartI2Cert [17, 2, 4] [] = true := by decide +kernel
theorem partI2_158_ok : checkPartI2Cert [1, 10, 20] [] = true := by decide +kernel
theorem partI2_163_ok : checkPartI2Cert [1, 2, 28] [] = true := by decide +kernel
theorem partI2_165_h14_15_ok : checkPartI2CertRange [1, 2, 4, 8] 14 15 [(.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0])] = true := by decide +kernel
theorem partI2_169_h15_d10_16_ok : checkPartI2CertRangeD [1, 2, 4, 24] 15 10 16 [(.S 3 33503356 (.S 0 224 (.S 3 18 (.L 0) (.E [1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0])) (.S 1 134192668 (.S 2 134192668 (.S 3 18 (.L 0) (.E [1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0])) (.E [1,1,1,1,1,1,0,0,0])) (.E [1,1,1,1,1,1,0,0,0]))) (.L 1)), (.S 3 72 (.L 0) (.E [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]))] = true := by decide +kernel
theorem partI2_170_h13_d14_32_ok : checkPartI2CertRangeD [1, 2, 4, 8, 16] 13 14 32 [] = true := by decide +kernel
theorem partI2_170_h15_d8_13_ok : checkPartI2CertRangeD [1, 2, 4, 8, 16] 15 8 13 [] = true := by decide +kernel
theorem partI2_170_h15_d13_14_ok : checkPartI2CertRangeD [1, 2, 4, 8, 16] 15 13 14 [] = true := by decide +kernel
theorem partI2_170_h15_d15_w1_2_ok : checkPartI2CertRangeDW [1, 2, 4, 8, 16] 15 15 1 2 [(.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])] = true := by decide +kernel

end Koala6972.Band2283.RescueTables

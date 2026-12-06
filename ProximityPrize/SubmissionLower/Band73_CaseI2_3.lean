import ProximityPrize.SubmissionLower.Band73_CaseI2Cert

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 200000000
set_option maxRecDepth 60000

namespace Koala6972.Band2283.RescueTables

theorem partI2_6_h0_3_ok : checkPartI2CertRange [4, 8, 16] 0 3 [] = true := by decide +kernel
theorem partI2_8_ok : checkPartI2Cert [10, 16] [] = true := by decide +kernel
theorem partI2_16_ok : checkPartI2Cert [22, 8] [] = true := by decide +kernel
theorem partI2_25_ok : checkPartI2Cert [10, 20] [] = true := by decide +kernel
theorem partI2_30_ok : checkPartI2Cert [2, 12, 16] [] = true := by decide +kernel
theorem partI2_31_ok : checkPartI2Cert [2, 4, 8] [(.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0])] = true := by decide +kernel
theorem partI2_35_h0_7_ok : checkPartI2CertRange [2, 4, 8, 16] 0 7 [] = true := by decide +kernel
theorem partI2_44_ok : checkPartI2Cert [5, 8] [] = true := by decide +kernel
theorem partI2_56_ok : checkPartI2Cert [1, 12] [] = true := by decide +kernel
theorem partI2_60_h0_7_ok : checkPartI2CertRange [1, 4, 8] 0 7 [] = true := by decide +kernel
theorem partI2_64_h7_d8_16_ok : checkPartI2CertRangeD [1, 4, 8, 16] 7 8 16 [] = true := by decide +kernel
theorem partI2_64_h14_d0_4_ok : checkPartI2CertRangeD [1, 4, 8, 16] 14 0 4 [] = true := by decide +kernel
theorem partI2_64_h14_d4_6_ok : checkPartI2CertRangeD [1, 4, 8, 16] 14 4 6 [] = true := by decide +kernel
theorem partI2_64_h15_d4_6_ok : checkPartI2CertRangeD [1, 4, 8, 16] 15 4 6 [] = true := by decide +kernel
theorem partI2_72_ok : checkPartI2Cert [15, 16] [] = true := by decide +kernel
theorem partI2_82_ok : checkPartI2Cert [27, 4] [] = true := by decide +kernel
theorem partI2_91_ok : checkPartI2Cert [3, 20, 8] [] = true := by decide +kernel
theorem partI2_98_ok : checkPartI2Cert [9, 2] [] = true := by decide +kernel
theorem partI2_113_ok : checkPartI2Cert [5, 18] [] = true := by decide +kernel
theorem partI2_118_ok : checkPartI2Cert [13, 2, 16] [] = true := by decide +kernel
theorem partI2_130_ok : checkPartI2Cert [1, 22] [] = true := by decide +kernel
theorem partI2_141_ok : checkPartI2Cert [17, 6, 8] [] = true := by decide +kernel
theorem partI2_153_ok : checkPartI2Cert [9, 2, 20] [] = true := by decide +kernel
theorem partI2_157_ok : checkPartI2Cert [1, 26, 4] [] = true := by decide +kernel
theorem partI2_164_ok : checkPartI2Cert [1, 2, 12, 16] [] = true := by decide +kernel
theorem partI2_166_ok : checkPartI2Cert [17, 2, 4, 8] [] = true := by decide +kernel
theorem partI2_169_h14_15_ok : checkPartI2CertRange [1, 2, 4, 24] 14 15 [(.S 3 20971552 (.E [0,0,0,0,0,0,0,0,0]) (.L 32))] = true := by decide +kernel
theorem partI2_170_h14_d14_32_ok : checkPartI2CertRangeD [1, 2, 4, 8, 16] 14 14 32 [] = true := by decide +kernel
theorem partI2_170_h15_d0_8_ok : checkPartI2CertRangeD [1, 2, 4, 8, 16] 15 0 8 [] = true := by decide +kernel
theorem partI2_170_h15_d15_w2_3_ok : checkPartI2CertRangeDW [1, 2, 4, 8, 16] 15 15 2 3 [(.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])] = true := by decide +kernel
theorem partI2_170_h15_d16_32_ok : checkPartI2CertRangeD [1, 2, 4, 8, 16] 15 16 32 [] = true := by decide +kernel

end Koala6972.Band2283.RescueTables

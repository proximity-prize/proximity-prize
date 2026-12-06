import ProximityPrize.SubmissionLower.Band73_CaseI2Cert

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 200000000
set_option maxRecDepth 60000

namespace Koala6972.Band2283.RescueTables

theorem partI2_6_h5_7_ok : checkPartI2CertRange [4, 8, 16] 5 7 [] = true := by decide +kernel
theorem partI2_6_h7_d4_8_ok : checkPartI2CertRangeD [4, 8, 16] 7 4 8 [] = true := by decide +kernel
theorem partI2_10_ok : checkPartI2Cert [18, 8] [] = true := by decide +kernel
theorem partI2_18_ok : checkPartI2Cert [6, 8, 16] [] = true := by decide +kernel
theorem partI2_19_ok : checkPartI2Cert [2, 4] [] = true := by decide +kernel
theorem partI2_32_ok : checkPartI2Cert [18, 4, 8] [] = true := by decide +kernel
theorem partI2_35_h15_d14_16_ok : checkPartI2CertRangeD [2, 4, 8, 16] 15 14 16 [(.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])] = true := by decide +kernel
theorem partI2_36_ok : checkPartI2Cert [1, 16] [] = true := by decide +kernel
theorem partI2_49_ok : checkPartI2Cert [17, 4] [] = true := by decide +kernel
theorem partI2_60_h7_d7_w0_1_ok : checkPartI2CertRangeDW [1, 4, 8] 7 7 0 1 [(.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0])] = true := by decide +kernel
theorem partI2_64_h7_d0_5_ok : checkPartI2CertRangeD [1, 4, 8, 16] 7 0 5 [] = true := by decide +kernel
theorem partI2_64_h7_d5_7_ok : checkPartI2CertRangeD [1, 4, 8, 16] 7 5 7 [] = true := by decide +kernel
theorem partI2_64_h7_d7_w2_3_ok : checkPartI2CertRangeDW [1, 4, 8, 16] 7 7 2 3 [] = true := by decide +kernel
theorem partI2_66_ok : checkPartI2Cert [11, 16] [] = true := by decide +kernel
theorem partI2_75_ok : checkPartI2Cert [7, 24] [] = true := by decide +kernel
theorem partI2_84_ok : checkPartI2Cert [11, 4, 16] [] = true := by decide +kernel
theorem partI2_86_ok : checkPartI2Cert [19, 12] [] = true := by decide +kernel
theorem partI2_102_ok : checkPartI2Cert [1, 10] [] = true := by decide +kernel
theorem partI2_107_ok : checkPartI2Cert [17, 2, 8] [] = true := by decide +kernel
theorem partI2_119_ok : checkPartI2Cert [5, 10] [] = true := by decide +kernel
theorem partI2_123_ok : checkPartI2Cert [5, 2, 8] [(.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0])] = true := by decide +kernel
theorem partI2_127_ok : checkPartI2Cert [5, 2, 8, 16] [] = true := by decide +kernel
theorem partI2_134_ok : checkPartI2Cert [9, 22] [] = true := by decide +kernel
theorem partI2_135_ok : checkPartI2Cert [9, 6, 16] [] = true := by decide +kernel
theorem partI2_148_ok : checkPartI2Cert [1, 2, 20] [] = true := by decide +kernel
theorem partI2_159_ok : checkPartI2Cert [1, 10, 4, 16] [] = true := by decide +kernel
theorem partI2_161_ok : checkPartI2Cert [17, 2, 12] [] = true := by decide +kernel
theorem partI2_170_h14_d0_14_ok : checkPartI2CertRangeD [1, 2, 4, 8, 16] 14 0 14 [] = true := by decide +kernel
theorem partI2_170_h15_d14_15_ok : checkPartI2CertRangeD [1, 2, 4, 8, 16] 15 14 15 [] = true := by decide +kernel
theorem partI2_170_h15_d15_w3_4_ok : checkPartI2CertRangeDW [1, 2, 4, 8, 16] 15 15 3 4 [(.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])] = true := by decide +kernel
theorem partI2_170_h31_d0_7_ok : checkPartI2CertRangeD [1, 2, 4, 8, 16] 31 0 7 [] = true := by decide +kernel

end Koala6972.Band2283.RescueTables

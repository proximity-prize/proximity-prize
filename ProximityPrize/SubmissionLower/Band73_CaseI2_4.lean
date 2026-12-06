import ProximityPrize.SubmissionLower.Band73_CaseI2Cert

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 200000000
set_option maxRecDepth 60000

namespace Koala6972.Band2283.RescueTables

theorem partI2_0_ok : checkPartI2Cert [8, 16] [] = true := by decide +kernel
theorem partI2_5_ok : checkPartI2Cert [4, 24] [] = true := by decide +kernel
theorem partI2_15_ok : checkPartI2Cert [6, 8] [] = true := by decide +kernel
theorem partI2_24_ok : checkPartI2Cert [26, 4] [] = true := by decide +kernel
theorem partI2_35_h8_14_ok : checkPartI2CertRange [2, 4, 8, 16] 8 14 [] = true := by decide +kernel
theorem partI2_35_h14_d6_14_ok : checkPartI2CertRangeD [2, 4, 8, 16] 14 6 14 [] = true := by decide +kernel
theorem partI2_41_ok : checkPartI2Cert [1, 8, 16] [] = true := by decide +kernel
theorem partI2_43_ok : checkPartI2Cert [13, 16] [] = true := by decide +kernel
theorem partI2_54_ok : checkPartI2Cert [9, 20] [] = true := by decide +kernel
theorem partI2_64_h7_d7_w1_2_ok : checkPartI2CertRangeDW [1, 4, 8, 16] 7 7 1 2 [] = true := by decide +kernel
theorem partI2_64_h15_d0_4_ok : checkPartI2CertRangeD [1, 4, 8, 16] 15 0 4 [] = true := by decide +kernel
theorem partI2_71_ok : checkPartI2Cert [7, 16] [] = true := by decide +kernel
theorem partI2_81_ok : checkPartI2Cert [11, 4] [] = true := by decide +kernel
theorem partI2_88_ok : checkPartI2Cert [3, 12, 16] [] = true := by decide +kernel
theorem partI2_89_ok : checkPartI2Cert [3, 4, 8] [(.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0])] = true := by decide +kernel
theorem partI2_93_ok : checkPartI2Cert [3, 4, 8, 16] [(.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])] = true := by decide +kernel
theorem partI2_96_ok : checkPartI2Cert [1, 18] [] = true := by decide +kernel
theorem partI2_108_ok : checkPartI2Cert [1, 18, 8] [] = true := by decide +kernel
theorem partI2_112_ok : checkPartI2Cert [21, 2] [] = true := by decide +kernel
theorem partI2_129_ok : checkPartI2Cert [17, 6] [] = true := by decide +kernel
theorem partI2_139_ok : checkPartI2Cert [1, 14, 16] [] = true := by decide +kernel
theorem partI2_143_ok : checkPartI2Cert [1, 6, 24] [] = true := by decide +kernel
theorem partI2_151_ok : checkPartI2Cert [25, 2, 4] [] = true := by decide +kernel
theorem partI2_162_ok : checkPartI2Cert [1, 18, 12] [] = true := by decide +kernel
theorem partI2_165_h15_16_ok : checkPartI2CertRange [1, 2, 4, 8] 15 16 [(.E [1,0,0,0,0,0,0,0,0]), (.E [1,0,0,0,0,0,0,0,0]), (.E [1,0,0,0,0,0,0,0,0]), (.E [1,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,1,0,0,0,0]), (.E [0,0,0,0,1,0,0,0,0]), (.E [0,0,0,0,1,0,0,0,0]), (.E [0,0,0,0,1,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,1]), (.E [0,0,0,0,0,0,0,0,1]), (.E [0,0,0,0,0,0,0,0,1]), (.E [0,0,0,0,0,0,0,0,1]), (.E [0,0,0,0,0,32,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,32,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,32,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,32,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,32,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,32,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,32,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,32,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32])] = true := by decide +kernel
theorem partI2_170_h13_d0_13_ok : checkPartI2CertRangeD [1, 2, 4, 8, 16] 13 0 13 [] = true := by decide +kernel
theorem partI2_170_h16_28_ok : checkPartI2CertRange [1, 2, 4, 8, 16] 16 28 [] = true := by decide +kernel
theorem partI2_170_h28_d12_w4_5_ok : checkPartI2CertRangeDW [1, 2, 4, 8, 16] 28 12 4 5 [] = true := by decide +kernel
theorem partI2_170_h29_d9_13_ok : checkPartI2CertRangeD [1, 2, 4, 8, 16] 29 9 13 [] = true := by decide +kernel
theorem partI2_170_h31_d29_32_ok : checkPartI2CertRangeD [1, 2, 4, 8, 16] 31 29 32 [(.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])] = true := by decide +kernel

end Koala6972.Band2283.RescueTables

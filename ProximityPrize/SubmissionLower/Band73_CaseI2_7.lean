import ProximityPrize.SubmissionLower.Band73_CaseI2Cert

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 200000000
set_option maxRecDepth 60000

namespace Koala6972.Band2283.RescueTables

theorem partI2_1_ok : checkPartI2Cert [4, 16] [] = true := by decide +kernel
theorem partI2_2_ok : checkPartI2Cert [12, 16] [] = true := by decide +kernel
theorem partI2_3_ok : checkPartI2Cert [4, 8] [] = true := by decide +kernel
theorem partI2_11_ok : checkPartI2Cert [2, 24] [] = true := by decide +kernel
theorem partI2_20_ok : checkPartI2Cert [18, 4] [] = true := by decide +kernel
theorem partI2_33_ok : checkPartI2Cert [2, 20, 8] [] = true := by decide +kernel
theorem partI2_35_h14_d0_6_ok : checkPartI2CertRangeD [2, 4, 8, 16] 14 0 6 [] = true := by decide +kernel
theorem partI2_37_ok : checkPartI2Cert [9, 16] [] = true := by decide +kernel
theorem partI2_38_ok : checkPartI2Cert [1, 8] [] = true := by decide +kernel
theorem partI2_47_ok : checkPartI2Cert [5, 8, 16] [] = true := by decide +kernel
theorem partI2_50_ok : checkPartI2Cert [1, 20] [] = true := by decide +kernel
theorem partI2_60_h7_d7_w2_3_ok : checkPartI2CertRangeDW [1, 4, 8] 7 7 2 3 [(.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0])] = true := by decide +kernel
theorem partI2_64_h15_d6_11_ok : checkPartI2CertRangeD [1, 4, 8, 16] 15 6 11 [] = true := by decide +kernel
theorem partI2_67_ok : checkPartI2Cert [3, 8] [] = true := by decide +kernel
theorem partI2_77_ok : checkPartI2Cert [3, 4] [] = true := by decide +kernel
theorem partI2_87_ok : checkPartI2Cert [3, 28] [] = true := by decide +kernel
theorem partI2_97_ok : checkPartI2Cert [1, 2, 16] [] = true := by decide +kernel
theorem partI2_103_ok : checkPartI2Cert [17, 10] [] = true := by decide +kernel
theorem partI2_120_ok : checkPartI2Cert [21, 10] [] = true := by decide +kernel
theorem partI2_122_ok : checkPartI2Cert [5, 10, 16] [] = true := by decide +kernel
theorem partI2_136_ok : checkPartI2Cert [1, 14] [] = true := by decide +kernel
theorem partI2_142_ok : checkPartI2Cert [1, 22, 8] [] = true := by decide +kernel
theorem partI2_149_ok : checkPartI2Cert [1, 2, 4, 16] [] = true := by decide +kernel
theorem partI2_155_ok : checkPartI2Cert [1, 10, 4] [] = true := by decide +kernel
theorem partI2_167_ok : checkPartI2Cert [1, 18, 4, 8] [] = true := by decide +kernel
theorem partI2_168_ok : checkPartI2Cert [1, 2, 20, 8] [] = true := by decide +kernel
theorem partI2_169_h15_d7_10_ok : checkPartI2CertRangeD [1, 2, 4, 24] 15 7 10 [(.S 3 224 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 268410396 (.S 1 134192668 (.S 2 134192668 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 3 (.E [0,0,0,0,0,0,0,0,64]) (.E [0,0,0,0,0,0,0,0,0]))) (.S 2 134192668 (.S 3 3 (.E [0,0,0,0,0,0,0,0,64]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0]))) (.S 1 134192668 (.S 2 134192668 (.S 3 3 (.E [0,0,0,0,0,0,0,0,64]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0]))))] = true := by decide +kernel
theorem partI2_170_h13_d13_w0_4_ok : checkPartI2CertRangeDW [1, 2, 4, 8, 16] 13 13 0 4 [] = true := by decide +kernel
theorem partI2_170_h28_d0_12_ok : checkPartI2CertRangeD [1, 2, 4, 8, 16] 28 0 12 [] = true := by decide +kernel
theorem partI2_170_h30_d28_32_ok : checkPartI2CertRangeD [1, 2, 4, 8, 16] 30 28 32 [(.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])] = true := by decide +kernel
theorem partI2_170_h31_d12_15_ok : checkPartI2CertRangeD [1, 2, 4, 8, 16] 31 12 15 [] = true := by decide +kernel
theorem partI2_170_h31_d15_29_ok : checkPartI2CertRangeD [1, 2, 4, 8, 16] 31 15 29 [(.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])] = true := by decide +kernel

end Koala6972.Band2283.RescueTables

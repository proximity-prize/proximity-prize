import ProximityPrize.SubmissionLower.Band73_CaseI2Cert

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 200000000
set_option maxRecDepth 60000

namespace Koala6972.Band2283.RescueTables

theorem partI2_4_ok : checkPartI2Cert [20, 8] [] = true := by decide +kernel
theorem partI2_13_ok : checkPartI2Cert [6, 16] [] = true := by decide +kernel
theorem partI2_21_ok : checkPartI2Cert [2, 20] [] = true := by decide +kernel
theorem partI2_34_ok : checkPartI2Cert [2, 4, 24] [(.S 2 72 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))] = true := by decide +kernel
theorem partI2_39_ok : checkPartI2Cert [17, 8] [] = true := by decide +kernel
theorem partI2_52_ok : checkPartI2Cert [9, 4] [] = true := by decide +kernel
theorem partI2_60_h7_d7_w1_2_ok : checkPartI2CertRangeDW [1, 4, 8] 7 7 1 2 [(.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0])] = true := by decide +kernel
theorem partI2_61_ok : checkPartI2Cert [17, 4, 8] [] = true := by decide +kernel
theorem partI2_64_h6_d0_6_ok : checkPartI2CertRangeD [1, 4, 8, 16] 6 0 6 [] = true := by decide +kernel
theorem partI2_64_h8_14_ok : checkPartI2CertRange [1, 4, 8, 16] 8 14 [] = true := by decide +kernel
theorem partI2_64_h14_d10_16_ok : checkPartI2CertRangeD [1, 4, 8, 16] 14 10 16 [] = true := by decide +kernel
theorem partI2_68_ok : checkPartI2Cert [19, 8] [] = true := by decide +kernel
theorem partI2_78_ok : checkPartI2Cert [19, 4] [] = true := by decide +kernel
theorem partI2_80_ok : checkPartI2Cert [3, 4, 16] [] = true := by decide +kernel
theorem partI2_92_ok : checkPartI2Cert [3, 4, 24] [(.E [0,0,0,0,0,0,0,0,0])] = true := by decide +kernel
theorem partI2_94_ok : checkPartI2Cert [1, 2] [] = true := by decide +kernel
theorem partI2_104_ok : checkPartI2Cert [1, 26] [] = true := by decide +kernel
theorem partI2_106_ok : checkPartI2Cert [1, 2, 8] [] = true := by decide +kernel
theorem partI2_121_ok : checkPartI2Cert [5, 26] [] = true := by decide +kernel
theorem partI2_126_ok : checkPartI2Cert [5, 2, 24] [] = true := by decide +kernel
theorem partI2_131_ok : checkPartI2Cert [1, 6, 16] [] = true := by decide +kernel
theorem partI2_137_ok : checkPartI2Cert [17, 14] [] = true := by decide +kernel
theorem partI2_147_ok : checkPartI2Cert [1, 18, 4] [] = true := by decide +kernel
theorem partI2_150_ok : checkPartI2Cert [9, 2, 4] [(.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0]), (.E [0,0,0,0,0,0,0,0,0])] = true := by decide +kernel
theorem partI2_160_ok : checkPartI2Cert [1, 2, 12] [] = true := by decide +kernel
theorem partI2_169_h0_13_ok : checkPartI2CertRange [1, 2, 4, 24] 0 13 [] = true := by decide +kernel
theorem partI2_169_h13_14_ok : checkPartI2CertRange [1, 2, 4, 24] 13 14 [] = true := by decide +kernel
theorem partI2_170_h0_13_ok : checkPartI2CertRange [1, 2, 4, 8, 16] 0 13 [] = true := by decide +kernel
theorem partI2_170_h13_d13_w4_5_ok : checkPartI2CertRangeDW [1, 2, 4, 8, 16] 13 13 4 5 [] = true := by decide +kernel
theorem partI2_170_h15_d15_w4_5_ok : checkPartI2CertRangeDW [1, 2, 4, 8, 16] 15 15 4 5 [] = true := by decide +kernel
theorem partI2_170_h28_d12_w0_4_ok : checkPartI2CertRangeDW [1, 2, 4, 8, 16] 28 12 0 4 [] = true := by decide +kernel
theorem partI2_170_h30_d0_12_ok : checkPartI2CertRangeD [1, 2, 4, 8, 16] 30 0 12 [] = true := by decide +kernel

end Koala6972.Band2283.RescueTables

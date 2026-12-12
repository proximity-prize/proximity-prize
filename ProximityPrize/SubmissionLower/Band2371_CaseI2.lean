import ProximityPrize.SubmissionLower.Band2371_CaseI2_0
import ProximityPrize.SubmissionLower.Band2371_CaseI2_1
import ProximityPrize.SubmissionLower.Band2371_CaseI2_2
import ProximityPrize.SubmissionLower.Band2371_CaseI2_3
import ProximityPrize.SubmissionLower.Band2371_CaseI2_4
import ProximityPrize.SubmissionLower.Band2371_CaseI2_5
import ProximityPrize.SubmissionLower.Band2371_CaseI2_6
import ProximityPrize.SubmissionLower.Band2371_CaseI2_7
import ProximityPrize.SubmissionLower.Band2371_CaseI2_8
import ProximityPrize.SubmissionLower.Band2371_CaseI2_9
import ProximityPrize.SubmissionLower.Band2371_CaseI2_10
import ProximityPrize.SubmissionLower.Band2371_CaseI2_11
import ProximityPrize.SubmissionLower.Band2371_CaseI2_12
import ProximityPrize.SubmissionLower.Band2371_CaseI2_13
import ProximityPrize.SubmissionLower.Band2371_CaseI2_14
import ProximityPrize.SubmissionLower.Band2371_CaseI2_15

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

namespace Koala6977.Band2371.RescueTables

theorem caseI2_all_ok (part : List ℕ) (hpart : part ∈ allPartitions)
    (hmask dmask w4f d4f : ℕ)
    (hhm : hmask < 1 <<< part.length) (hdm : dmask < 1 <<< part.length)
    (hsub : (dmask &&& hmask) = dmask)
    (hw4 : w4f < part.length) (hd4 : d4f < part.length) :
    ComboI2CertOk part
      ((prunedProfs (nonaffMask part) (slotsMaskOf part hmask) (slotsMaskOf part dmask)).map
        (mkFastProf (nonaffMask part)))
      hmask dmask w4f d4f := by
  unfold allPartitions at hpart
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_0_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_1_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_2_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_3_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_4_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_5_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_6_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_7_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_8_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_9_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_10_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_11_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_12_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_13_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_14_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_15_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_16_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_17_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_18_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_19_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_20_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_21_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_22_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_23_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_24_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_25_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_26_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_27_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_28_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_29_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_30_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_31_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_32_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_33_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_34_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_35_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_36_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_37_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_38_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_39_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_40_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_41_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_42_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_43_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_44_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_45_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_46_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_47_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_48_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_49_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_50_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_51_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_52_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_53_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_54_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_55_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_56_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_57_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_58_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_59_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 7
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_60_h0_7_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
      subst hhmeq
      by_cases hdm_0 : dmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_60_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
      · 
        have hdmeq : dmask = 7 := by simp at hdm hw4 hd4; omega
        subst hdmeq
        by_cases hwf_0 : w4f < 2
        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h7_d7_w0_2_ok (by omega) hwf_0 hd4
        · 
          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h7_d7_w2_3_ok (by omega) hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_61_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_62_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_63_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 7
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_64_h0_7_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 8
      · have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
        subst hhmeq
        by_cases hdm_0 : dmask < 7
        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
        · 
          exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h7_d7_16_ok (by omega) hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 15
        · exact comboI2CertOk_of_checkPartI2CertRange partI2_64_h8_15_ok (by omega) hhm_2 hdm hsub hw4 hd4
        · 
          have hhmeq : hmask = 15 := by simp at hhm hdm hw4 hd4; omega
          subst hhmeq
          by_cases hdm_0 : dmask < 11
          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h15_d0_11_ok (by omega) hdm_0 hsub hw4 hd4
          · 
            exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h15_d11_16_ok (by omega) hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_65_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_66_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_67_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_68_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_69_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_70_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_71_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_72_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_73_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_74_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_75_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_76_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_77_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_78_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_79_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_80_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_81_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_82_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_83_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_84_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_85_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_86_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_87_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_88_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_89_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_90_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_91_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_92_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_93_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_94_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_95_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_96_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_97_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_98_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_99_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_100_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_101_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_102_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_103_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_104_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_105_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_106_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_107_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_108_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_109_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_110_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_111_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_112_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_113_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_114_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_115_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_116_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_117_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_118_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_119_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_120_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_121_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_122_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_123_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_124_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_125_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_126_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_127_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_128_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_129_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_130_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_131_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_132_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_133_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_134_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_135_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_136_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_137_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_138_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_139_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_140_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_141_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_142_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_143_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_144_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_145_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_146_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_147_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_148_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_149_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_150_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_151_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_152_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_153_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_154_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_155_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_156_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_157_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_158_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_159_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_160_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_161_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_162_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_163_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_164_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 13
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_165_h0_13_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 14
      · exact comboI2CertOk_of_checkPartI2CertRange partI2_165_h13_14_ok (by omega) hhm_1 hdm hsub hw4 hd4
      · 
        exact comboI2CertOk_of_checkPartI2CertRange partI2_165_h14_16_ok (by omega) hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_166_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_167_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_168_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 15
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_169_h0_15_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      exact comboI2CertOk_of_checkPartI2CertRange partI2_169_h15_16_ok (by omega) hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 13
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_170_h0_13_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 14
      · have hhmeq : hmask = 13 := by simp at hhm hdm hw4 hd4; omega
        subst hhmeq
        by_cases hdm_0 : dmask < 13
        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h13_d0_13_ok (by omega) hdm_0 hsub hw4 hd4
        · 
          exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h13_d13_32_ok (by omega) hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 15
        · exact comboI2CertOk_of_checkPartI2CertRange partI2_170_h14_15_ok (by omega) hhm_2 hdm hsub hw4 hd4
        · 
          by_cases hhm_3 : hmask < 16
          · have hhmeq : hmask = 15 := by simp at hhm hdm hw4 hd4; omega
            subst hhmeq
            by_cases hdm_0 : dmask < 11
            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h15_d0_11_ok (by omega) hdm_0 hsub hw4 hd4
            · 
              exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h15_d11_32_ok (by omega) hdm hsub hw4 hd4
          · 
            by_cases hhm_4 : hmask < 23
            · exact comboI2CertOk_of_checkPartI2CertRange partI2_170_h16_23_ok (by omega) hhm_4 hdm hsub hw4 hd4
            · 
              by_cases hhm_5 : hmask < 24
              · have hhmeq : hmask = 23 := by simp at hhm hdm hw4 hd4; omega
                subst hhmeq
                by_cases hdm_0 : dmask < 23
                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h23_d0_23_ok (by omega) hdm_0 hsub hw4 hd4
                · 
                  exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h23_d23_32_ok (by omega) hdm hsub hw4 hd4
              · 
                by_cases hhm_6 : hmask < 29
                · exact comboI2CertOk_of_checkPartI2CertRange partI2_170_h24_29_ok (by omega) hhm_6 hdm hsub hw4 hd4
                · 
                  by_cases hhm_7 : hmask < 30
                  · have hhmeq : hmask = 29 := by simp at hhm hdm hw4 hd4; omega
                    subst hhmeq
                    by_cases hdm_0 : dmask < 13
                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h29_d0_13_ok (by omega) hdm_0 hsub hw4 hd4
                    · 
                      by_cases hdm_1 : dmask < 21
                      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h29_d13_21_ok (by omega) hdm_1 hsub hw4 hd4
                      · 
                        by_cases hdm_2 : dmask < 25
                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h29_d21_25_ok (by omega) hdm_2 hsub hw4 hd4
                        · 
                          by_cases hdm_3 : dmask < 29
                          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h29_d25_29_ok (by omega) hdm_3 hsub hw4 hd4
                          · 
                            exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h29_d29_32_ok (by omega) hdm hsub hw4 hd4
                  · 
                    by_cases hhm_8 : hmask < 31
                    · exact comboI2CertOk_of_checkPartI2CertRange partI2_170_h30_31_ok (by omega) hhm_8 hdm hsub hw4 hd4
                    · 
                      have hhmeq : hmask = 31 := by simp at hhm hdm hw4 hd4; omega
                      subst hhmeq
                      by_cases hdm_0 : dmask < 31
                      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h31_d0_31_ok (by omega) hdm_0 hsub hw4 hd4
                      · 
                        exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h31_d31_32_ok (by omega) hdm hsub hw4 hd4
  cases hpart

end Koala6977.Band2371.RescueTables

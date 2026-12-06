import ProximityPrize.SubmissionLower.Band73L_CaseI2_0
import ProximityPrize.SubmissionLower.Band73L_CaseI2_1
import ProximityPrize.SubmissionLower.Band73L_CaseI2_2
import ProximityPrize.SubmissionLower.Band73L_CaseI2_3
import ProximityPrize.SubmissionLower.Band73L_CaseI2_4
import ProximityPrize.SubmissionLower.Band73L_CaseI2_5
import ProximityPrize.SubmissionLower.Band73L_CaseI2_6
import ProximityPrize.SubmissionLower.Band73L_CaseI2_7

namespace LowBand

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

namespace Koala6972.Band2283.RescueTables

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
  · 
    by_cases hhm_0 : hmask < 3
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_6_h0_3_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 5
      · exact comboI2CertOk_of_checkPartI2CertRange partI2_6_h3_5_ok (by omega) hhm_1 hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 7
        · exact comboI2CertOk_of_checkPartI2CertRange partI2_6_h5_7_ok (by omega) hhm_2 hdm hsub hw4 hd4
        · 
          have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
          subst hhmeq
          by_cases hdm_0 : dmask < 4
          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_6_h7_d0_4_ok (by omega) hdm_0 hsub hw4 hd4
          · 
            exact comboI2CertOk_of_checkPartI2CertRangeD partI2_6_h7_d4_8_ok (by omega) hdm hsub hw4 hd4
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
  · 
    by_cases hhm_0 : hmask < 7
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_35_h0_7_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 8
      · have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
        subst hhmeq
        by_cases hdm_0 : dmask < 7
        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_35_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
        · 
          exact comboI2CertOk_of_checkPartI2CertRangeD partI2_35_h7_d7_16_ok (by omega) hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 14
        · exact comboI2CertOk_of_checkPartI2CertRange partI2_35_h8_14_ok (by omega) hhm_2 hdm hsub hw4 hd4
        · 
          by_cases hhm_3 : hmask < 15
          · have hhmeq : hmask = 14 := by simp at hhm hdm hw4 hd4; omega
            subst hhmeq
            by_cases hdm_0 : dmask < 6
            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_35_h14_d0_6_ok (by omega) hdm_0 hsub hw4 hd4
            · 
              by_cases hdm_1 : dmask < 14
              · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_35_h14_d6_14_ok (by omega) hdm_1 hsub hw4 hd4
              · 
                exact comboI2CertOk_of_checkPartI2CertRangeD partI2_35_h14_d14_16_ok (by omega) hdm hsub hw4 hd4
          · 
            have hhmeq : hmask = 15 := by simp at hhm hdm hw4 hd4; omega
            subst hhmeq
            by_cases hdm_0 : dmask < 14
            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_35_h15_d0_14_ok (by omega) hdm_0 hsub hw4 hd4
            · 
              exact comboI2CertOk_of_checkPartI2CertRangeD partI2_35_h15_d14_16_ok (by omega) hdm hsub hw4 hd4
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
        have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
        subst hdmeq
        by_cases hwm_0 : w4f < 1
        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h7_d7_w0_1_ok (by omega) hwm_0 hd4
        · 
          by_cases hwm_1 : w4f < 2
          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h7_d7_w1_2_ok (by omega) hwm_1 hd4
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
    by_cases hhm_0 : hmask < 6
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_64_h0_6_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 7
      · have hhmeq : hmask = 6 := by simp at hhm hdm hw4 hd4; omega
        subst hhmeq
        by_cases hdm_0 : dmask < 6
        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h6_d0_6_ok (by omega) hdm_0 hsub hw4 hd4
        · 
          exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h6_d6_16_ok (by omega) hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 8
        · have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
          subst hhmeq
          by_cases hdm_0 : dmask < 5
          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h7_d0_5_ok (by omega) hdm_0 hsub hw4 hd4
          · 
            by_cases hdm_1 : dmask < 7
            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h7_d5_7_ok (by omega) hdm_1 hsub hw4 hd4
            · 
              by_cases hdm_2 : dmask < 8
              · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
                subst hdmeq
                by_cases hwm_0 : w4f < 1
                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d7_w0_1_ok (by omega) hwm_0 hd4
                · 
                  by_cases hwm_1 : w4f < 2
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d7_w1_2_ok (by omega) hwm_1 hd4
                  · 
                    by_cases hwm_2 : w4f < 3
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d7_w2_3_ok (by omega) hwm_2 hd4
                    · 
                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d7_w3_4_ok (by omega) hw4 hd4
              · 
                exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h7_d8_16_ok (by omega) hdm hsub hw4 hd4
        · 
          by_cases hhm_3 : hmask < 14
          · exact comboI2CertOk_of_checkPartI2CertRange partI2_64_h8_14_ok (by omega) hhm_3 hdm hsub hw4 hd4
          · 
            by_cases hhm_4 : hmask < 15
            · have hhmeq : hmask = 14 := by simp at hhm hdm hw4 hd4; omega
              subst hhmeq
              by_cases hdm_0 : dmask < 4
              · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h14_d0_4_ok (by omega) hdm_0 hsub hw4 hd4
              · 
                by_cases hdm_1 : dmask < 6
                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h14_d4_6_ok (by omega) hdm_1 hsub hw4 hd4
                · 
                  by_cases hdm_2 : dmask < 10
                  · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h14_d6_10_ok (by omega) hdm_2 hsub hw4 hd4
                  · 
                    exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h14_d10_16_ok (by omega) hdm hsub hw4 hd4
            · 
              have hhmeq : hmask = 15 := by simp at hhm hdm hw4 hd4; omega
              subst hhmeq
              by_cases hdm_0 : dmask < 4
              · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h15_d0_4_ok (by omega) hdm_0 hsub hw4 hd4
              · 
                by_cases hdm_1 : dmask < 6
                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h15_d4_6_ok (by omega) hdm_1 hsub hw4 hd4
                · 
                  by_cases hdm_2 : dmask < 11
                  · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h15_d6_11_ok (by omega) hdm_2 hsub hw4 hd4
                  · 
                    by_cases hdm_3 : dmask < 15
                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h15_d11_15_ok (by omega) hdm_3 hsub hw4 hd4
                    · 
                      exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h15_d15_16_ok (by omega) hdm hsub hw4 hd4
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
      · have hhmeq : hmask = 13 := by simp at hhm hdm hw4 hd4; omega
        subst hhmeq
        by_cases hdm_0 : dmask < 13
        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_165_h13_d0_13_ok (by omega) hdm_0 hsub hw4 hd4
        · 
          exact comboI2CertOk_of_checkPartI2CertRangeD partI2_165_h13_d13_16_ok (by omega) hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 15
        · exact comboI2CertOk_of_checkPartI2CertRange partI2_165_h14_15_ok (by omega) hhm_2 hdm hsub hw4 hd4
        · 
          exact comboI2CertOk_of_checkPartI2CertRange partI2_165_h15_16_ok (by omega) hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_166_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_167_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_168_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 13
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_169_h0_13_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 14
      · exact comboI2CertOk_of_checkPartI2CertRange partI2_169_h13_14_ok (by omega) hhm_1 hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 15
        · exact comboI2CertOk_of_checkPartI2CertRange partI2_169_h14_15_ok (by omega) hhm_2 hdm hsub hw4 hd4
        · 
          have hhmeq : hmask = 15 := by simp at hhm hdm hw4 hd4; omega
          subst hhmeq
          by_cases hdm_0 : dmask < 7
          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_169_h15_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
          · 
            by_cases hdm_1 : dmask < 10
            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_169_h15_d7_10_ok (by omega) hdm_1 hsub hw4 hd4
            · 
              exact comboI2CertOk_of_checkPartI2CertRangeD partI2_169_h15_d10_16_ok (by omega) hdm hsub hw4 hd4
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
          by_cases hdm_1 : dmask < 14
          · have hdmeq : dmask = 13 := by simp at hhm hdm hw4 hd4; omega
            subst hdmeq
            by_cases hwm_0 : w4f < 4
            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h13_d13_w0_4_ok (by omega) hwm_0 hd4
            · 
              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h13_d13_w4_5_ok (by omega) hw4 hd4
          · 
            exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h13_d14_32_ok (by omega) hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 15
        · have hhmeq : hmask = 14 := by simp at hhm hdm hw4 hd4; omega
          subst hhmeq
          by_cases hdm_0 : dmask < 14
          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h14_d0_14_ok (by omega) hdm_0 hsub hw4 hd4
          · 
            exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h14_d14_32_ok (by omega) hdm hsub hw4 hd4
        · 
          by_cases hhm_3 : hmask < 16
          · have hhmeq : hmask = 15 := by simp at hhm hdm hw4 hd4; omega
            subst hhmeq
            by_cases hdm_0 : dmask < 8
            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h15_d0_8_ok (by omega) hdm_0 hsub hw4 hd4
            · 
              by_cases hdm_1 : dmask < 13
              · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h15_d8_13_ok (by omega) hdm_1 hsub hw4 hd4
              · 
                by_cases hdm_2 : dmask < 14
                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h15_d13_14_ok (by omega) hdm_2 hsub hw4 hd4
                · 
                  by_cases hdm_3 : dmask < 15
                  · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h15_d14_15_ok (by omega) hdm_3 hsub hw4 hd4
                  · 
                    by_cases hdm_4 : dmask < 16
                    · have hdmeq : dmask = 15 := by simp at hhm hdm hw4 hd4; omega
                      subst hdmeq
                      by_cases hwm_0 : w4f < 1
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d15_w0_1_ok (by omega) hwm_0 hd4
                      · 
                        by_cases hwm_1 : w4f < 2
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d15_w1_2_ok (by omega) hwm_1 hd4
                        · 
                          by_cases hwm_2 : w4f < 3
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d15_w2_3_ok (by omega) hwm_2 hd4
                          · 
                            by_cases hwm_3 : w4f < 4
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d15_w3_4_ok (by omega) hwm_3 hd4
                            · 
                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d15_w4_5_ok (by omega) hw4 hd4
                    · 
                      exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h15_d16_32_ok (by omega) hdm hsub hw4 hd4
          · 
            by_cases hhm_4 : hmask < 28
            · exact comboI2CertOk_of_checkPartI2CertRange partI2_170_h16_28_ok (by omega) hhm_4 hdm hsub hw4 hd4
            · 
              by_cases hhm_5 : hmask < 29
              · have hhmeq : hmask = 28 := by simp at hhm hdm hw4 hd4; omega
                subst hhmeq
                by_cases hdm_0 : dmask < 12
                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h28_d0_12_ok (by omega) hdm_0 hsub hw4 hd4
                · 
                  by_cases hdm_1 : dmask < 13
                  · have hdmeq : dmask = 12 := by simp at hhm hdm hw4 hd4; omega
                    subst hdmeq
                    by_cases hwm_0 : w4f < 4
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h28_d12_w0_4_ok (by omega) hwm_0 hd4
                    · 
                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h28_d12_w4_5_ok (by omega) hw4 hd4
                  · 
                    exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h28_d13_32_ok (by omega) hdm hsub hw4 hd4
              · 
                by_cases hhm_6 : hmask < 30
                · have hhmeq : hmask = 29 := by simp at hhm hdm hw4 hd4; omega
                  subst hhmeq
                  by_cases hdm_0 : dmask < 9
                  · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h29_d0_9_ok (by omega) hdm_0 hsub hw4 hd4
                  · 
                    by_cases hdm_1 : dmask < 13
                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h29_d9_13_ok (by omega) hdm_1 hsub hw4 hd4
                    · 
                      by_cases hdm_2 : dmask < 28
                      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h29_d13_28_ok (by omega) hdm_2 hsub hw4 hd4
                      · 
                        by_cases hdm_3 : dmask < 29
                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h29_d28_29_ok (by omega) hdm_3 hsub hw4 hd4
                        · 
                          exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h29_d29_32_ok (by omega) hdm hsub hw4 hd4
                · 
                  by_cases hhm_7 : hmask < 31
                  · have hhmeq : hmask = 30 := by simp at hhm hdm hw4 hd4; omega
                    subst hhmeq
                    by_cases hdm_0 : dmask < 12
                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h30_d0_12_ok (by omega) hdm_0 hsub hw4 hd4
                    · 
                      by_cases hdm_1 : dmask < 28
                      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h30_d12_28_ok (by omega) hdm_1 hsub hw4 hd4
                      · 
                        exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h30_d28_32_ok (by omega) hdm hsub hw4 hd4
                  · 
                    have hhmeq : hmask = 31 := by simp at hhm hdm hw4 hd4; omega
                    subst hhmeq
                    by_cases hdm_0 : dmask < 7
                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h31_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
                    · 
                      by_cases hdm_1 : dmask < 12
                      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h31_d7_12_ok (by omega) hdm_1 hsub hw4 hd4
                      · 
                        by_cases hdm_2 : dmask < 15
                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h31_d12_15_ok (by omega) hdm_2 hsub hw4 hd4
                        · 
                          by_cases hdm_3 : dmask < 29
                          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h31_d15_29_ok (by omega) hdm_3 hsub hw4 hd4
                          · 
                            exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h31_d29_32_ok (by omega) hdm hsub hw4 hd4
  cases hpart

end Koala6972.Band2283.RescueTables

end LowBand

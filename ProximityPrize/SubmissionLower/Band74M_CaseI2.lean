import ProximityPrize.SubmissionLower.Band74M_CaseI2_0
import ProximityPrize.SubmissionLower.Band74M_CaseI2_1
import ProximityPrize.SubmissionLower.Band74M_CaseI2_2
import ProximityPrize.SubmissionLower.Band74M_CaseI2_3
import ProximityPrize.SubmissionLower.Band74M_CaseI2_4
import ProximityPrize.SubmissionLower.Band74M_CaseI2_5
import ProximityPrize.SubmissionLower.Band74M_CaseI2_6
import ProximityPrize.SubmissionLower.Band74M_CaseI2_7

namespace Band74M

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

namespace Koala6974.Band74M.RescueTables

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
  · 
    exact comboI2CertOk_of_checkPartI2CertRange partI2_5_h0_4_ok (by omega) hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 5
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_6_h0_5_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 6
      · have hhmeq : hmask = 5 := by simp at hhm hdm hw4 hd4; omega
        subst hhmeq
        by_cases hdm_0 : dmask < 5
        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_6_h5_d0_5_ok (by omega) hdm_0 hsub hw4 hd4
        · 
          by_cases hdm_1 : dmask < 6
          · have hdmeq : dmask = 5 := by simp at hhm hdm hw4 hd4; omega
            subst hdmeq
            by_cases hwm_0 : w4f < 1
            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_6_h5_d5_w0_1_ok (by omega) hwm_0 hd4
            · 
              by_cases hwm_1 : w4f < 2
              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_6_h5_d5_w1_2_ok (by omega) hwm_1 hd4
              · 
                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_6_h5_d5_w2_3_ok (by omega) hw4 hd4
          · 
            exact comboI2CertOk_of_checkPartI2CertRangeD partI2_6_h5_d6_8_ok (by omega) hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 7
        · exact comboI2CertOk_of_checkPartI2CertRange partI2_6_h6_7_ok (by omega) hhm_2 hdm hsub hw4 hd4
        · 
          have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
          subst hhmeq
          by_cases hdm_0 : dmask < 3
          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_6_h7_d0_3_ok (by omega) hdm_0 hsub hw4 hd4
          · 
            by_cases hdm_1 : dmask < 5
            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_6_h7_d3_5_ok (by omega) hdm_1 hsub hw4 hd4
            · 
              by_cases hdm_2 : dmask < 6
              · have hdmeq : dmask = 5 := by simp at hhm hdm hw4 hd4; omega
                subst hdmeq
                by_cases hwm_0 : w4f < 1
                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_6_h7_d5_w0_1_ok (by omega) hwm_0 hd4
                · 
                  by_cases hwm_1 : w4f < 2
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_6_h7_d5_w1_2_ok (by omega) hwm_1 hd4
                  · 
                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_6_h7_d5_w2_3_ok (by omega) hw4 hd4
              · 
                by_cases hdm_3 : dmask < 7
                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_6_h7_d6_7_ok (by omega) hdm_3 hsub hw4 hd4
                · 
                  have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
                  subst hdmeq
                  by_cases hwm_0 : w4f < 1
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_6_h7_d7_w0_1_ok (by omega) hwm_0 hd4
                  · 
                    by_cases hwm_1 : w4f < 2
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_6_h7_d7_w1_2_ok (by omega) hwm_1 hd4
                    · 
                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_6_h7_d7_w2_3_ok (by omega) hw4 hd4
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
  · 
    exact comboI2CertOk_of_checkPartI2CertRange partI2_12_h0_8_ok (by omega) hhm hdm hsub hw4 hd4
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
  · 
    exact comboI2CertOk_of_checkPartI2CertRange partI2_22_h0_8_ok (by omega) hhm hdm hsub hw4 hd4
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
  · 
    by_cases hhm_0 : hmask < 6
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_31_h0_6_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 7
      · have hhmeq : hmask = 6 := by simp at hhm hdm hw4 hd4; omega
        subst hhmeq
        by_cases hdm_0 : dmask < 6
        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_31_h6_d0_6_ok (by omega) hdm_0 hsub hw4 hd4
        · 
          by_cases hdm_1 : dmask < 7
          · have hdmeq : dmask = 6 := by simp at hhm hdm hw4 hd4; omega
            subst hdmeq
            by_cases hwm_0 : w4f < 1
            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_31_h6_d6_w0_1_ok (by omega) hwm_0 hd4
            · 
              by_cases hwm_1 : w4f < 2
              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_31_h6_d6_w1_2_ok (by omega) hwm_1 hd4
              · 
                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_31_h6_d6_w2_3_ok (by omega) hw4 hd4
          · 
            exact comboI2CertOk_of_checkPartI2CertRangeD partI2_31_h6_d7_8_ok (by omega) hdm hsub hw4 hd4
      · 
        have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
        subst hhmeq
        by_cases hdm_0 : dmask < 6
        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_31_h7_d0_6_ok (by omega) hdm_0 hsub hw4 hd4
        · 
          by_cases hdm_1 : dmask < 7
          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_31_h7_d6_7_ok (by omega) hdm_1 hsub hw4 hd4
          · 
            have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
            subst hdmeq
            by_cases hwm_0 : w4f < 1
            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_31_h7_d7_w0_1_ok (by omega) hwm_0 hd4
            · 
              by_cases hwm_1 : w4f < 2
              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_31_h7_d7_w1_2_ok (by omega) hwm_1 hd4
              · 
                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_31_h7_d7_w2_3_ok (by omega) hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_32_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    exact comboI2CertOk_of_checkPartI2CertRange partI2_33_h0_8_ok (by omega) hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 6
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_34_h0_6_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRange partI2_34_h6_7_ok (by omega) hhm_1 hdm hsub hw4 hd4
      · 
        have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
        subst hhmeq
        by_cases hdm_0 : dmask < 6
        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_34_h7_d0_6_ok (by omega) hdm_0 hsub hw4 hd4
        · 
          by_cases hdm_1 : dmask < 7
          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_34_h7_d6_7_ok (by omega) hdm_1 hsub hw4 hd4
          · 
            have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
            subst hdmeq
            by_cases hwm_0 : w4f < 1
            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_34_h7_d7_w0_1_ok (by omega) hwm_0 hd4
            · 
              by_cases hwm_1 : w4f < 2
              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_34_h7_d7_w1_2_ok (by omega) hwm_1 hd4
              · 
                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_34_h7_d7_w2_3_ok (by omega) hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 4
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_35_h0_4_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRange partI2_35_h4_7_ok (by omega) hhm_1 hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 8
        · have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
          subst hhmeq
          by_cases hdm_0 : dmask < 6
          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_35_h7_d0_6_ok (by omega) hdm_0 hsub hw4 hd4
          · 
            by_cases hdm_1 : dmask < 7
            · have hdmeq : dmask = 6 := by simp at hhm hdm hw4 hd4; omega
              subst hdmeq
              by_cases hwm_0 : w4f < 1
              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h7_d6_w0_1_ok (by omega) hwm_0 hd4
              · 
                by_cases hwm_1 : w4f < 2
                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h7_d6_w1_2_ok (by omega) hwm_1 hd4
                · 
                  by_cases hwm_2 : w4f < 3
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h7_d6_w2_3_ok (by omega) hwm_2 hd4
                  · 
                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h7_d6_w3_4_ok (by omega) hw4 hd4
            · 
              by_cases hdm_2 : dmask < 8
              · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
                subst hdmeq
                by_cases hwm_0 : w4f < 1
                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h7_d7_w0_1_ok (by omega) hwm_0 hd4
                · 
                  by_cases hwm_1 : w4f < 2
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h7_d7_w1_2_ok (by omega) hwm_1 hd4
                  · 
                    by_cases hwm_2 : w4f < 3
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h7_d7_w2_3_ok (by omega) hwm_2 hd4
                    · 
                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h7_d7_w3_4_ok (by omega) hw4 hd4
              · 
                exact comboI2CertOk_of_checkPartI2CertRangeD partI2_35_h7_d8_16_ok (by omega) hdm hsub hw4 hd4
        · 
          by_cases hhm_3 : hmask < 11
          · exact comboI2CertOk_of_checkPartI2CertRange partI2_35_h8_11_ok (by omega) hhm_3 hdm hsub hw4 hd4
          · 
            by_cases hhm_4 : hmask < 12
            · have hhmeq : hmask = 11 := by simp at hhm hdm hw4 hd4; omega
              subst hhmeq
              by_cases hdm_0 : dmask < 11
              · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_35_h11_d0_11_ok (by omega) hdm_0 hsub hw4 hd4
              · 
                by_cases hdm_1 : dmask < 12
                · have hdmeq : dmask = 11 := by simp at hhm hdm hw4 hd4; omega
                  subst hdmeq
                  by_cases hwm_0 : w4f < 1
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h11_d11_w0_1_ok (by omega) hwm_0 hd4
                  · 
                    by_cases hwm_1 : w4f < 2
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h11_d11_w1_2_ok (by omega) hwm_1 hd4
                    · 
                      by_cases hwm_2 : w4f < 3
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h11_d11_w2_3_ok (by omega) hwm_2 hd4
                      · 
                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h11_d11_w3_4_ok (by omega) hw4 hd4
                · 
                  exact comboI2CertOk_of_checkPartI2CertRangeD partI2_35_h11_d12_16_ok (by omega) hdm hsub hw4 hd4
            · 
              by_cases hhm_5 : hmask < 13
              · exact comboI2CertOk_of_checkPartI2CertRange partI2_35_h12_13_ok (by omega) hhm_5 hdm hsub hw4 hd4
              · 
                by_cases hhm_6 : hmask < 14
                · have hhmeq : hmask = 13 := by simp at hhm hdm hw4 hd4; omega
                  subst hhmeq
                  by_cases hdm_0 : dmask < 13
                  · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_35_h13_d0_13_ok (by omega) hdm_0 hsub hw4 hd4
                  · 
                    by_cases hdm_1 : dmask < 14
                    · have hdmeq : dmask = 13 := by simp at hhm hdm hw4 hd4; omega
                      subst hdmeq
                      by_cases hwm_0 : w4f < 1
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h13_d13_w0_1_ok (by omega) hwm_0 hd4
                      · 
                        by_cases hwm_1 : w4f < 2
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h13_d13_w1_2_ok (by omega) hwm_1 hd4
                        · 
                          by_cases hwm_2 : w4f < 3
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h13_d13_w2_3_ok (by omega) hwm_2 hd4
                          · 
                            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h13_d13_w3_4_ok (by omega) hw4 hd4
                    · 
                      exact comboI2CertOk_of_checkPartI2CertRangeD partI2_35_h13_d14_16_ok (by omega) hdm hsub hw4 hd4
                · 
                  by_cases hhm_7 : hmask < 15
                  · have hhmeq : hmask = 14 := by simp at hhm hdm hw4 hd4; omega
                    subst hhmeq
                    by_cases hdm_0 : dmask < 6
                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_35_h14_d0_6_ok (by omega) hdm_0 hsub hw4 hd4
                    · 
                      by_cases hdm_1 : dmask < 7
                      · have hdmeq : dmask = 6 := by simp at hhm hdm hw4 hd4; omega
                        subst hdmeq
                        by_cases hwm_0 : w4f < 1
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h14_d6_w0_1_ok (by omega) hwm_0 hd4
                        · 
                          by_cases hwm_1 : w4f < 2
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h14_d6_w1_2_ok (by omega) hwm_1 hd4
                          · 
                            by_cases hwm_2 : w4f < 3
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h14_d6_w2_3_ok (by omega) hwm_2 hd4
                            · 
                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h14_d6_w3_4_ok (by omega) hw4 hd4
                      · 
                        by_cases hdm_2 : dmask < 12
                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_35_h14_d7_12_ok (by omega) hdm_2 hsub hw4 hd4
                        · 
                          by_cases hdm_3 : dmask < 14
                          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_35_h14_d12_14_ok (by omega) hdm_3 hsub hw4 hd4
                          · 
                            by_cases hdm_4 : dmask < 15
                            · have hdmeq : dmask = 14 := by simp at hhm hdm hw4 hd4; omega
                              subst hdmeq
                              by_cases hwm_0 : w4f < 1
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h14_d14_w0_1_ok (by omega) hwm_0 hd4
                              · 
                                by_cases hwm_1 : w4f < 2
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h14_d14_w1_2_ok (by omega) hwm_1 hd4
                                · 
                                  by_cases hwm_2 : w4f < 3
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h14_d14_w2_3_ok (by omega) hwm_2 hd4
                                  · 
                                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h14_d14_w3_4_ok (by omega) hw4 hd4
                            · 
                              exact comboI2CertOk_of_checkPartI2CertRangeD partI2_35_h14_d15_16_ok (by omega) hdm hsub hw4 hd4
                  · 
                    have hhmeq : hmask = 15 := by simp at hhm hdm hw4 hd4; omega
                    subst hhmeq
                    by_cases hdm_0 : dmask < 3
                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_35_h15_d0_3_ok (by omega) hdm_0 hsub hw4 hd4
                    · 
                      by_cases hdm_1 : dmask < 4
                      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_35_h15_d3_4_ok (by omega) hdm_1 hsub hw4 hd4
                      · 
                        by_cases hdm_2 : dmask < 5
                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_35_h15_d4_5_ok (by omega) hdm_2 hsub hw4 hd4
                        · 
                          by_cases hdm_3 : dmask < 6
                          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_35_h15_d5_6_ok (by omega) hdm_3 hsub hw4 hd4
                          · 
                            by_cases hdm_4 : dmask < 7
                            · have hdmeq : dmask = 6 := by simp at hhm hdm hw4 hd4; omega
                              subst hdmeq
                              by_cases hwm_0 : w4f < 1
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h15_d6_w0_1_ok (by omega) hwm_0 hd4
                              · 
                                by_cases hwm_1 : w4f < 2
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h15_d6_w1_2_ok (by omega) hwm_1 hd4
                                · 
                                  by_cases hwm_2 : w4f < 3
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h15_d6_w2_3_ok (by omega) hwm_2 hd4
                                  · 
                                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h15_d6_w3_4_ok (by omega) hw4 hd4
                            · 
                              by_cases hdm_5 : dmask < 8
                              · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
                                subst hdmeq
                                by_cases hwm_0 : w4f < 1
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h15_d7_w0_1_ok (by omega) hwm_0 hd4
                                · 
                                  by_cases hwm_1 : w4f < 2
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h15_d7_w1_2_ok (by omega) hwm_1 hd4
                                  · 
                                    by_cases hwm_2 : w4f < 3
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h15_d7_w2_3_ok (by omega) hwm_2 hd4
                                    · 
                                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h15_d7_w3_4_ok (by omega) hw4 hd4
                              · 
                                by_cases hdm_6 : dmask < 11
                                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_35_h15_d8_11_ok (by omega) hdm_6 hsub hw4 hd4
                                · 
                                  by_cases hdm_7 : dmask < 12
                                  · have hdmeq : dmask = 11 := by simp at hhm hdm hw4 hd4; omega
                                    subst hdmeq
                                    by_cases hwm_0 : w4f < 1
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h15_d11_w0_1_ok (by omega) hwm_0 hd4
                                    · 
                                      by_cases hwm_1 : w4f < 2
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h15_d11_w1_2_ok (by omega) hwm_1 hd4
                                      · 
                                        by_cases hwm_2 : w4f < 3
                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h15_d11_w2_3_ok (by omega) hwm_2 hd4
                                        · 
                                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h15_d11_w3_4_ok (by omega) hw4 hd4
                                  · 
                                    by_cases hdm_8 : dmask < 13
                                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_35_h15_d12_13_ok (by omega) hdm_8 hsub hw4 hd4
                                    · 
                                      by_cases hdm_9 : dmask < 14
                                      · have hdmeq : dmask = 13 := by simp at hhm hdm hw4 hd4; omega
                                        subst hdmeq
                                        by_cases hwm_0 : w4f < 1
                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h15_d13_w0_1_ok (by omega) hwm_0 hd4
                                        · 
                                          by_cases hwm_1 : w4f < 2
                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h15_d13_w1_2_ok (by omega) hwm_1 hd4
                                          · 
                                            by_cases hwm_2 : w4f < 3
                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h15_d13_w2_3_ok (by omega) hwm_2 hd4
                                            · 
                                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h15_d13_w3_4_ok (by omega) hw4 hd4
                                      · 
                                        by_cases hdm_10 : dmask < 15
                                        · have hdmeq : dmask = 14 := by simp at hhm hdm hw4 hd4; omega
                                          subst hdmeq
                                          by_cases hwm_0 : w4f < 1
                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h15_d14_w0_1_ok (by omega) hwm_0 hd4
                                          · 
                                            by_cases hwm_1 : w4f < 2
                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h15_d14_w1_2_ok (by omega) hwm_1 hd4
                                            · 
                                              by_cases hwm_2 : w4f < 3
                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h15_d14_w2_3_ok (by omega) hwm_2 hd4
                                              · 
                                                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h15_d14_w3_4_ok (by omega) hw4 hd4
                                        · 
                                          have hdmeq : dmask = 15 := by simp at hhm hdm hw4 hd4; omega
                                          subst hdmeq
                                          by_cases hwm_0 : w4f < 1
                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h15_d15_w0_1_ok (by omega) hwm_0 hd4
                                          · 
                                            by_cases hwm_1 : w4f < 2
                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h15_d15_w1_2_ok (by omega) hwm_1 hd4
                                            · 
                                              by_cases hwm_2 : w4f < 3
                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h15_d15_w2_3_ok (by omega) hwm_2 hd4
                                              · 
                                                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_35_h15_d15_w3_4_ok (by omega) hw4 hd4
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
  · 
    by_cases hhm_0 : hmask < 7
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_41_h0_7_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
      subst hhmeq
      by_cases hdm_0 : dmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_41_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
      · 
        have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
        subst hdmeq
        by_cases hwm_0 : w4f < 1
        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_41_h7_d7_w0_1_ok (by omega) hwm_0 hd4
        · 
          by_cases hwm_1 : w4f < 2
          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_41_h7_d7_w1_2_ok (by omega) hwm_1 hd4
          · 
            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_41_h7_d7_w2_3_ok (by omega) hw4 hd4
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
  · 
    by_cases hhm_0 : hmask < 7
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_47_h0_7_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
      subst hhmeq
      by_cases hdm_0 : dmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_47_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
      · 
        have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
        subst hdmeq
        by_cases hwm_0 : w4f < 1
        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_47_h7_d7_w0_1_ok (by omega) hwm_0 hd4
        · 
          by_cases hwm_1 : w4f < 2
          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_47_h7_d7_w1_2_ok (by omega) hwm_1 hd4
          · 
            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_47_h7_d7_w2_3_ok (by omega) hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_48_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_49_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_50_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 7
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_51_h0_7_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
      subst hhmeq
      by_cases hdm_0 : dmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_51_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
      · 
        have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
        subst hdmeq
        by_cases hwm_0 : w4f < 1
        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_51_h7_d7_w0_1_ok (by omega) hwm_0 hd4
        · 
          by_cases hwm_1 : w4f < 2
          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_51_h7_d7_w1_2_ok (by omega) hwm_1 hd4
          · 
            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_51_h7_d7_w2_3_ok (by omega) hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_52_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_53_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_54_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 7
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_55_h0_7_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
      subst hhmeq
      by_cases hdm_0 : dmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_55_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
      · 
        have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
        subst hdmeq
        by_cases hwm_0 : w4f < 1
        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_55_h7_d7_w0_1_ok (by omega) hwm_0 hd4
        · 
          by_cases hwm_1 : w4f < 2
          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_55_h7_d7_w1_2_ok (by omega) hwm_1 hd4
          · 
            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_55_h7_d7_w2_3_ok (by omega) hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_56_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_57_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    exact comboI2CertOk_of_checkPartI2CertRange partI2_58_h0_4_ok (by omega) hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 7
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_59_h0_7_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
      subst hhmeq
      by_cases hdm_0 : dmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_59_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
      · 
        have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
        subst hdmeq
        by_cases hwm_0 : w4f < 1
        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_59_h7_d7_w0_1_ok (by omega) hwm_0 hd4
        · 
          by_cases hwm_1 : w4f < 2
          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_59_h7_d7_w1_2_ok (by omega) hwm_1 hd4
          · 
            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_59_h7_d7_w2_3_ok (by omega) hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 3
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_60_h0_3_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 4
      · have hhmeq : hmask = 3 := by simp at hhm hdm hw4 hd4; omega
        subst hhmeq
        by_cases hdm_0 : dmask < 3
        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_60_h3_d0_3_ok (by omega) hdm_0 hsub hw4 hd4
        · 
          by_cases hdm_1 : dmask < 4
          · have hdmeq : dmask = 3 := by simp at hhm hdm hw4 hd4; omega
            subst hdmeq
            by_cases hwm_0 : w4f < 1
            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h3_d3_w0_1_ok (by omega) hwm_0 hd4
            · 
              by_cases hwm_1 : w4f < 2
              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h3_d3_w1_2_ok (by omega) hwm_1 hd4
              · 
                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h3_d3_w2_3_ok (by omega) hw4 hd4
          · 
            exact comboI2CertOk_of_checkPartI2CertRangeD partI2_60_h3_d4_8_ok (by omega) hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 5
        · exact comboI2CertOk_of_checkPartI2CertRange partI2_60_h4_5_ok (by omega) hhm_2 hdm hsub hw4 hd4
        · 
          by_cases hhm_3 : hmask < 6
          · have hhmeq : hmask = 5 := by simp at hhm hdm hw4 hd4; omega
            subst hhmeq
            by_cases hdm_0 : dmask < 5
            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_60_h5_d0_5_ok (by omega) hdm_0 hsub hw4 hd4
            · 
              by_cases hdm_1 : dmask < 6
              · have hdmeq : dmask = 5 := by simp at hhm hdm hw4 hd4; omega
                subst hdmeq
                by_cases hwm_0 : w4f < 1
                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h5_d5_w0_1_ok (by omega) hwm_0 hd4
                · 
                  by_cases hwm_1 : w4f < 2
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h5_d5_w1_2_ok (by omega) hwm_1 hd4
                  · 
                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h5_d5_w2_3_ok (by omega) hw4 hd4
              · 
                exact comboI2CertOk_of_checkPartI2CertRangeD partI2_60_h5_d6_8_ok (by omega) hdm hsub hw4 hd4
          · 
            by_cases hhm_4 : hmask < 7
            · exact comboI2CertOk_of_checkPartI2CertRange partI2_60_h6_7_ok (by omega) hhm_4 hdm hsub hw4 hd4
            · 
              have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
              subst hhmeq
              by_cases hdm_0 : dmask < 1
              · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_60_h7_d0_1_ok (by omega) hdm_0 hsub hw4 hd4
              · 
                by_cases hdm_1 : dmask < 2
                · have hdmeq : dmask = 1 := by simp at hhm hdm hw4 hd4; omega
                  subst hdmeq
                  by_cases hwm_0 : w4f < 1
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h7_d1_w0_1_ok (by omega) hwm_0 hd4
                  · 
                    by_cases hwm_1 : w4f < 2
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h7_d1_w1_2_ok (by omega) hwm_1 hd4
                    · 
                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h7_d1_w2_3_ok (by omega) hw4 hd4
                · 
                  by_cases hdm_2 : dmask < 3
                  · have hdmeq : dmask = 2 := by simp at hhm hdm hw4 hd4; omega
                    subst hdmeq
                    by_cases hwm_0 : w4f < 1
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h7_d2_w0_1_ok (by omega) hwm_0 hd4
                    · 
                      by_cases hwm_1 : w4f < 2
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h7_d2_w1_2_ok (by omega) hwm_1 hd4
                      · 
                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h7_d2_w2_3_ok (by omega) hw4 hd4
                  · 
                    by_cases hdm_3 : dmask < 4
                    · have hdmeq : dmask = 3 := by simp at hhm hdm hw4 hd4; omega
                      subst hdmeq
                      by_cases hwm_0 : w4f < 1
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h7_d3_w0_1_ok (by omega) hwm_0 hd4
                      · 
                        by_cases hwm_1 : w4f < 2
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h7_d3_w1_2_ok (by omega) hwm_1 hd4
                        · 
                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h7_d3_w2_3_ok (by omega) hw4 hd4
                    · 
                      by_cases hdm_4 : dmask < 5
                      · have hdmeq : dmask = 4 := by simp at hhm hdm hw4 hd4; omega
                        subst hdmeq
                        by_cases hwm_0 : w4f < 1
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h7_d4_w0_1_ok (by omega) hwm_0 hd4
                        · 
                          by_cases hwm_1 : w4f < 2
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h7_d4_w1_2_ok (by omega) hwm_1 hd4
                          · 
                            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h7_d4_w2_3_ok (by omega) hw4 hd4
                      · 
                        by_cases hdm_5 : dmask < 6
                        · have hdmeq : dmask = 5 := by simp at hhm hdm hw4 hd4; omega
                          subst hdmeq
                          by_cases hwm_0 : w4f < 1
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h7_d5_w0_1_ok (by omega) hwm_0 hd4
                          · 
                            by_cases hwm_1 : w4f < 2
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h7_d5_w1_2_ok (by omega) hwm_1 hd4
                            · 
                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h7_d5_w2_3_ok (by omega) hw4 hd4
                        · 
                          by_cases hdm_6 : dmask < 7
                          · have hdmeq : dmask = 6 := by simp at hhm hdm hw4 hd4; omega
                            subst hdmeq
                            by_cases hwm_0 : w4f < 1
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h7_d6_w0_1_ok (by omega) hwm_0 hd4
                            · 
                              by_cases hwm_1 : w4f < 2
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h7_d6_w1_2_ok (by omega) hwm_1 hd4
                              · 
                                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_60_h7_d6_w2_3_ok (by omega) hw4 hd4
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
  · 
    by_cases hhm_0 : hmask < 7
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_61_h0_7_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
      subst hhmeq
      by_cases hdm_0 : dmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_61_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
      · 
        have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
        subst hdmeq
        by_cases hwm_0 : w4f < 1
        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_61_h7_d7_w0_1_ok (by omega) hwm_0 hd4
        · 
          by_cases hwm_1 : w4f < 2
          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_61_h7_d7_w1_2_ok (by omega) hwm_1 hd4
          · 
            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_61_h7_d7_w2_3_ok (by omega) hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 7
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_62_h0_7_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
      subst hhmeq
      by_cases hdm_0 : dmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_62_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
      · 
        have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
        subst hdmeq
        by_cases hwm_0 : w4f < 1
        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_62_h7_d7_w0_1_ok (by omega) hwm_0 hd4
        · 
          by_cases hwm_1 : w4f < 2
          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_62_h7_d7_w1_2_ok (by omega) hwm_1 hd4
          · 
            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_62_h7_d7_w2_3_ok (by omega) hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 5
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_63_h0_5_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 6
      · have hhmeq : hmask = 5 := by simp at hhm hdm hw4 hd4; omega
        subst hhmeq
        by_cases hdm_0 : dmask < 5
        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_63_h5_d0_5_ok (by omega) hdm_0 hsub hw4 hd4
        · 
          by_cases hdm_1 : dmask < 6
          · have hdmeq : dmask = 5 := by simp at hhm hdm hw4 hd4; omega
            subst hdmeq
            by_cases hwm_0 : w4f < 1
            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_63_h5_d5_w0_1_ok (by omega) hwm_0 hd4
            · 
              by_cases hwm_1 : w4f < 2
              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_63_h5_d5_w1_2_ok (by omega) hwm_1 hd4
              · 
                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_63_h5_d5_w2_3_ok (by omega) hw4 hd4
          · 
            exact comboI2CertOk_of_checkPartI2CertRangeD partI2_63_h5_d6_8_ok (by omega) hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 7
        · have hhmeq : hmask = 6 := by simp at hhm hdm hw4 hd4; omega
          subst hhmeq
          by_cases hdm_0 : dmask < 4
          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_63_h6_d0_4_ok (by omega) hdm_0 hsub hw4 hd4
          · 
            by_cases hdm_1 : dmask < 6
            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_63_h6_d4_6_ok (by omega) hdm_1 hsub hw4 hd4
            · 
              exact comboI2CertOk_of_checkPartI2CertRangeD partI2_63_h6_d6_8_ok (by omega) hdm hsub hw4 hd4
        · 
          have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
          subst hhmeq
          by_cases hdm_0 : dmask < 2
          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_63_h7_d0_2_ok (by omega) hdm_0 hsub hw4 hd4
          · 
            by_cases hdm_1 : dmask < 3
            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_63_h7_d2_3_ok (by omega) hdm_1 hsub hw4 hd4
            · 
              by_cases hdm_2 : dmask < 4
              · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_63_h7_d3_4_ok (by omega) hdm_2 hsub hw4 hd4
              · 
                by_cases hdm_3 : dmask < 5
                · have hdmeq : dmask = 4 := by simp at hhm hdm hw4 hd4; omega
                  subst hdmeq
                  by_cases hwm_0 : w4f < 1
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_63_h7_d4_w0_1_ok (by omega) hwm_0 hd4
                  · 
                    by_cases hwm_1 : w4f < 2
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_63_h7_d4_w1_2_ok (by omega) hwm_1 hd4
                    · 
                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_63_h7_d4_w2_3_ok (by omega) hw4 hd4
                · 
                  by_cases hdm_4 : dmask < 6
                  · have hdmeq : dmask = 5 := by simp at hhm hdm hw4 hd4; omega
                    subst hdmeq
                    by_cases hwm_0 : w4f < 1
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_63_h7_d5_w0_1_ok (by omega) hwm_0 hd4
                    · 
                      by_cases hwm_1 : w4f < 2
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_63_h7_d5_w1_2_ok (by omega) hwm_1 hd4
                      · 
                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_63_h7_d5_w2_3_ok (by omega) hw4 hd4
                  · 
                    by_cases hdm_5 : dmask < 7
                    · have hdmeq : dmask = 6 := by simp at hhm hdm hw4 hd4; omega
                      subst hdmeq
                      by_cases hwm_0 : w4f < 1
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_63_h7_d6_w0_1_ok (by omega) hwm_0 hd4
                      · 
                        by_cases hwm_1 : w4f < 2
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_63_h7_d6_w1_2_ok (by omega) hwm_1 hd4
                        · 
                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_63_h7_d6_w2_3_ok (by omega) hw4 hd4
                    · 
                      have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
                      subst hdmeq
                      by_cases hwm_0 : w4f < 1
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_63_h7_d7_w0_1_ok (by omega) hwm_0 hd4
                      · 
                        by_cases hwm_1 : w4f < 2
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_63_h7_d7_w1_2_ok (by omega) hwm_1 hd4
                        · 
                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_63_h7_d7_w2_3_ok (by omega) hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 3
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_64_h0_3_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 4
      · have hhmeq : hmask = 3 := by simp at hhm hdm hw4 hd4; omega
        subst hhmeq
        by_cases hdm_0 : dmask < 3
        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h3_d0_3_ok (by omega) hdm_0 hsub hw4 hd4
        · 
          by_cases hdm_1 : dmask < 4
          · have hdmeq : dmask = 3 := by simp at hhm hdm hw4 hd4; omega
            subst hdmeq
            by_cases hwm_0 : w4f < 1
            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h3_d3_w0_1_ok (by omega) hwm_0 hd4
            · 
              by_cases hwm_1 : w4f < 2
              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h3_d3_w1_2_ok (by omega) hwm_1 hd4
              · 
                by_cases hwm_2 : w4f < 3
                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h3_d3_w2_3_ok (by omega) hwm_2 hd4
                · 
                  exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h3_d3_w3_4_ok (by omega) hw4 hd4
          · 
            exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h3_d4_16_ok (by omega) hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 5
        · exact comboI2CertOk_of_checkPartI2CertRange partI2_64_h4_5_ok (by omega) hhm_2 hdm hsub hw4 hd4
        · 
          by_cases hhm_3 : hmask < 6
          · have hhmeq : hmask = 5 := by simp at hhm hdm hw4 hd4; omega
            subst hhmeq
            by_cases hdm_0 : dmask < 5
            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h5_d0_5_ok (by omega) hdm_0 hsub hw4 hd4
            · 
              by_cases hdm_1 : dmask < 6
              · have hdmeq : dmask = 5 := by simp at hhm hdm hw4 hd4; omega
                subst hdmeq
                by_cases hwm_0 : w4f < 1
                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h5_d5_w0_1_ok (by omega) hwm_0 hd4
                · 
                  by_cases hwm_1 : w4f < 2
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h5_d5_w1_2_ok (by omega) hwm_1 hd4
                  · 
                    by_cases hwm_2 : w4f < 3
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h5_d5_w2_3_ok (by omega) hwm_2 hd4
                    · 
                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h5_d5_w3_4_ok (by omega) hw4 hd4
              · 
                exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h5_d6_16_ok (by omega) hdm hsub hw4 hd4
          · 
            by_cases hhm_4 : hmask < 7
            · have hhmeq : hmask = 6 := by simp at hhm hdm hw4 hd4; omega
              subst hhmeq
              by_cases hdm_0 : dmask < 4
              · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h6_d0_4_ok (by omega) hdm_0 hsub hw4 hd4
              · 
                by_cases hdm_1 : dmask < 6
                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h6_d4_6_ok (by omega) hdm_1 hsub hw4 hd4
                · 
                  exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h6_d6_16_ok (by omega) hdm hsub hw4 hd4
            · 
              by_cases hhm_5 : hmask < 8
              · have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
                subst hhmeq
                by_cases hdm_0 : dmask < 1
                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h7_d0_1_ok (by omega) hdm_0 hsub hw4 hd4
                · 
                  by_cases hdm_1 : dmask < 2
                  · have hdmeq : dmask = 1 := by simp at hhm hdm hw4 hd4; omega
                    subst hdmeq
                    by_cases hwm_0 : w4f < 1
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d1_w0_1_ok (by omega) hwm_0 hd4
                    · 
                      by_cases hwm_1 : w4f < 2
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d1_w1_2_ok (by omega) hwm_1 hd4
                      · 
                        by_cases hwm_2 : w4f < 3
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d1_w2_3_ok (by omega) hwm_2 hd4
                        · 
                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d1_w3_4_ok (by omega) hw4 hd4
                  · 
                    by_cases hdm_2 : dmask < 3
                    · have hdmeq : dmask = 2 := by simp at hhm hdm hw4 hd4; omega
                      subst hdmeq
                      by_cases hwm_0 : w4f < 1
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d2_w0_1_ok (by omega) hwm_0 hd4
                      · 
                        by_cases hwm_1 : w4f < 2
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d2_w1_2_ok (by omega) hwm_1 hd4
                        · 
                          by_cases hwm_2 : w4f < 3
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d2_w2_3_ok (by omega) hwm_2 hd4
                          · 
                            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d2_w3_4_ok (by omega) hw4 hd4
                    · 
                      by_cases hdm_3 : dmask < 4
                      · have hdmeq : dmask = 3 := by simp at hhm hdm hw4 hd4; omega
                        subst hdmeq
                        by_cases hwm_0 : w4f < 1
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d3_w0_1_ok (by omega) hwm_0 hd4
                        · 
                          by_cases hwm_1 : w4f < 2
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d3_w1_2_ok (by omega) hwm_1 hd4
                          · 
                            by_cases hwm_2 : w4f < 3
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d3_w2_3_ok (by omega) hwm_2 hd4
                            · 
                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d3_w3_4_ok (by omega) hw4 hd4
                      · 
                        by_cases hdm_4 : dmask < 5
                        · have hdmeq : dmask = 4 := by simp at hhm hdm hw4 hd4; omega
                          subst hdmeq
                          by_cases hwm_0 : w4f < 1
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d4_w0_1_ok (by omega) hwm_0 hd4
                          · 
                            by_cases hwm_1 : w4f < 2
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d4_w1_2_ok (by omega) hwm_1 hd4
                            · 
                              by_cases hwm_2 : w4f < 3
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d4_w2_3_ok (by omega) hwm_2 hd4
                              · 
                                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d4_w3_4_ok (by omega) hw4 hd4
                        · 
                          by_cases hdm_5 : dmask < 6
                          · have hdmeq : dmask = 5 := by simp at hhm hdm hw4 hd4; omega
                            subst hdmeq
                            by_cases hwm_0 : w4f < 1
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d5_w0_1_ok (by omega) hwm_0 hd4
                            · 
                              by_cases hwm_1 : w4f < 2
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d5_w1_2_ok (by omega) hwm_1 hd4
                              · 
                                by_cases hwm_2 : w4f < 3
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d5_w2_3_ok (by omega) hwm_2 hd4
                                · 
                                  exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d5_w3_4_ok (by omega) hw4 hd4
                          · 
                            by_cases hdm_6 : dmask < 7
                            · have hdmeq : dmask = 6 := by simp at hhm hdm hw4 hd4; omega
                              subst hdmeq
                              by_cases hwm_0 : w4f < 1
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d6_w0_1_ok (by omega) hwm_0 hd4
                              · 
                                by_cases hwm_1 : w4f < 2
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d6_w1_2_ok (by omega) hwm_1 hd4
                                · 
                                  by_cases hwm_2 : w4f < 3
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d6_w2_3_ok (by omega) hwm_2 hd4
                                  · 
                                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h7_d6_w3_4_ok (by omega) hw4 hd4
                            · 
                              by_cases hdm_7 : dmask < 8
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
                by_cases hhm_6 : hmask < 10
                · exact comboI2CertOk_of_checkPartI2CertRange partI2_64_h8_10_ok (by omega) hhm_6 hdm hsub hw4 hd4
                · 
                  by_cases hhm_7 : hmask < 11
                  · exact comboI2CertOk_of_checkPartI2CertRange partI2_64_h10_11_ok (by omega) hhm_7 hdm hsub hw4 hd4
                  · 
                    by_cases hhm_8 : hmask < 12
                    · have hhmeq : hmask = 11 := by simp at hhm hdm hw4 hd4; omega
                      subst hhmeq
                      by_cases hdm_0 : dmask < 2
                      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h11_d0_2_ok (by omega) hdm_0 hsub hw4 hd4
                      · 
                        by_cases hdm_1 : dmask < 3
                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h11_d2_3_ok (by omega) hdm_1 hsub hw4 hd4
                        · 
                          by_cases hdm_2 : dmask < 4
                          · have hdmeq : dmask = 3 := by simp at hhm hdm hw4 hd4; omega
                            subst hdmeq
                            by_cases hwm_0 : w4f < 1
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h11_d3_w0_1_ok (by omega) hwm_0 hd4
                            · 
                              by_cases hwm_1 : w4f < 2
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h11_d3_w1_2_ok (by omega) hwm_1 hd4
                              · 
                                by_cases hwm_2 : w4f < 3
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h11_d3_w2_3_ok (by omega) hwm_2 hd4
                                · 
                                  exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h11_d3_w3_4_ok (by omega) hw4 hd4
                          · 
                            by_cases hdm_3 : dmask < 9
                            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h11_d4_9_ok (by omega) hdm_3 hsub hw4 hd4
                            · 
                              by_cases hdm_4 : dmask < 10
                              · have hdmeq : dmask = 9 := by simp at hhm hdm hw4 hd4; omega
                                subst hdmeq
                                by_cases hwm_0 : w4f < 1
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h11_d9_w0_1_ok (by omega) hwm_0 hd4
                                · 
                                  by_cases hwm_1 : w4f < 2
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h11_d9_w1_2_ok (by omega) hwm_1 hd4
                                  · 
                                    by_cases hwm_2 : w4f < 3
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h11_d9_w2_3_ok (by omega) hwm_2 hd4
                                    · 
                                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h11_d9_w3_4_ok (by omega) hw4 hd4
                              · 
                                by_cases hdm_5 : dmask < 11
                                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h11_d10_11_ok (by omega) hdm_5 hsub hw4 hd4
                                · 
                                  by_cases hdm_6 : dmask < 12
                                  · have hdmeq : dmask = 11 := by simp at hhm hdm hw4 hd4; omega
                                    subst hdmeq
                                    by_cases hwm_0 : w4f < 1
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h11_d11_w0_1_ok (by omega) hwm_0 hd4
                                    · 
                                      by_cases hwm_1 : w4f < 2
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h11_d11_w1_2_ok (by omega) hwm_1 hd4
                                      · 
                                        by_cases hwm_2 : w4f < 3
                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h11_d11_w2_3_ok (by omega) hwm_2 hd4
                                        · 
                                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h11_d11_w3_4_ok (by omega) hw4 hd4
                                  · 
                                    exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h11_d12_16_ok (by omega) hdm hsub hw4 hd4
                    · 
                      by_cases hhm_9 : hmask < 13
                      · exact comboI2CertOk_of_checkPartI2CertRange partI2_64_h12_13_ok (by omega) hhm_9 hdm hsub hw4 hd4
                      · 
                        by_cases hhm_10 : hmask < 14
                        · have hhmeq : hmask = 13 := by simp at hhm hdm hw4 hd4; omega
                          subst hhmeq
                          by_cases hdm_0 : dmask < 4
                          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h13_d0_4_ok (by omega) hdm_0 hsub hw4 hd4
                          · 
                            by_cases hdm_1 : dmask < 5
                            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h13_d4_5_ok (by omega) hdm_1 hsub hw4 hd4
                            · 
                              by_cases hdm_2 : dmask < 6
                              · have hdmeq : dmask = 5 := by simp at hhm hdm hw4 hd4; omega
                                subst hdmeq
                                by_cases hwm_0 : w4f < 1
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h13_d5_w0_1_ok (by omega) hwm_0 hd4
                                · 
                                  by_cases hwm_1 : w4f < 2
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h13_d5_w1_2_ok (by omega) hwm_1 hd4
                                  · 
                                    by_cases hwm_2 : w4f < 3
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h13_d5_w2_3_ok (by omega) hwm_2 hd4
                                    · 
                                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h13_d5_w3_4_ok (by omega) hw4 hd4
                              · 
                                by_cases hdm_3 : dmask < 9
                                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h13_d6_9_ok (by omega) hdm_3 hsub hw4 hd4
                                · 
                                  by_cases hdm_4 : dmask < 10
                                  · have hdmeq : dmask = 9 := by simp at hhm hdm hw4 hd4; omega
                                    subst hdmeq
                                    by_cases hwm_0 : w4f < 1
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h13_d9_w0_1_ok (by omega) hwm_0 hd4
                                    · 
                                      by_cases hwm_1 : w4f < 2
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h13_d9_w1_2_ok (by omega) hwm_1 hd4
                                      · 
                                        by_cases hwm_2 : w4f < 3
                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h13_d9_w2_3_ok (by omega) hwm_2 hd4
                                        · 
                                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h13_d9_w3_4_ok (by omega) hw4 hd4
                                  · 
                                    by_cases hdm_5 : dmask < 12
                                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h13_d10_12_ok (by omega) hdm_5 hsub hw4 hd4
                                    · 
                                      by_cases hdm_6 : dmask < 13
                                      · have hdmeq : dmask = 12 := by simp at hhm hdm hw4 hd4; omega
                                        subst hdmeq
                                        by_cases hwm_0 : w4f < 1
                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h13_d12_w0_1_ok (by omega) hwm_0 hd4
                                        · 
                                          by_cases hwm_1 : w4f < 2
                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h13_d12_w1_2_ok (by omega) hwm_1 hd4
                                          · 
                                            by_cases hwm_2 : w4f < 3
                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h13_d12_w2_3_ok (by omega) hwm_2 hd4
                                            · 
                                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h13_d12_w3_4_ok (by omega) hw4 hd4
                                      · 
                                        by_cases hdm_7 : dmask < 14
                                        · have hdmeq : dmask = 13 := by simp at hhm hdm hw4 hd4; omega
                                          subst hdmeq
                                          by_cases hwm_0 : w4f < 1
                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h13_d13_w0_1_ok (by omega) hwm_0 hd4
                                          · 
                                            by_cases hwm_1 : w4f < 2
                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h13_d13_w1_2_ok (by omega) hwm_1 hd4
                                            · 
                                              by_cases hwm_2 : w4f < 3
                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h13_d13_w2_3_ok (by omega) hwm_2 hd4
                                              · 
                                                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h13_d13_w3_4_ok (by omega) hw4 hd4
                                        · 
                                          exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h13_d14_16_ok (by omega) hdm hsub hw4 hd4
                        · 
                          by_cases hhm_11 : hmask < 15
                          · have hhmeq : hmask = 14 := by simp at hhm hdm hw4 hd4; omega
                            subst hhmeq
                            by_cases hdm_0 : dmask < 2
                            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h14_d0_2_ok (by omega) hdm_0 hsub hw4 hd4
                            · 
                              by_cases hdm_1 : dmask < 3
                              · have hdmeq : dmask = 2 := by simp at hhm hdm hw4 hd4; omega
                                subst hdmeq
                                by_cases hwm_0 : w4f < 1
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h14_d2_w0_1_ok (by omega) hwm_0 hd4
                                · 
                                  by_cases hwm_1 : w4f < 2
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h14_d2_w1_2_ok (by omega) hwm_1 hd4
                                  · 
                                    by_cases hwm_2 : w4f < 3
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h14_d2_w2_3_ok (by omega) hwm_2 hd4
                                    · 
                                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h14_d2_w3_4_ok (by omega) hw4 hd4
                              · 
                                by_cases hdm_2 : dmask < 4
                                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h14_d3_4_ok (by omega) hdm_2 hsub hw4 hd4
                                · 
                                  by_cases hdm_3 : dmask < 5
                                  · have hdmeq : dmask = 4 := by simp at hhm hdm hw4 hd4; omega
                                    subst hdmeq
                                    by_cases hwm_0 : w4f < 1
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h14_d4_w0_1_ok (by omega) hwm_0 hd4
                                    · 
                                      by_cases hwm_1 : w4f < 2
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h14_d4_w1_2_ok (by omega) hwm_1 hd4
                                      · 
                                        by_cases hwm_2 : w4f < 3
                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h14_d4_w2_3_ok (by omega) hwm_2 hd4
                                        · 
                                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h14_d4_w3_4_ok (by omega) hw4 hd4
                                  · 
                                    by_cases hdm_4 : dmask < 6
                                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h14_d5_6_ok (by omega) hdm_4 hsub hw4 hd4
                                    · 
                                      by_cases hdm_5 : dmask < 7
                                      · have hdmeq : dmask = 6 := by simp at hhm hdm hw4 hd4; omega
                                        subst hdmeq
                                        by_cases hwm_0 : w4f < 1
                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h14_d6_w0_1_ok (by omega) hwm_0 hd4
                                        · 
                                          by_cases hwm_1 : w4f < 2
                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h14_d6_w1_2_ok (by omega) hwm_1 hd4
                                          · 
                                            by_cases hwm_2 : w4f < 3
                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h14_d6_w2_3_ok (by omega) hwm_2 hd4
                                            · 
                                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h14_d6_w3_4_ok (by omega) hw4 hd4
                                      · 
                                        by_cases hdm_6 : dmask < 10
                                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h14_d7_10_ok (by omega) hdm_6 hsub hw4 hd4
                                        · 
                                          by_cases hdm_7 : dmask < 12
                                          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h14_d10_12_ok (by omega) hdm_7 hsub hw4 hd4
                                          · 
                                            by_cases hdm_8 : dmask < 13
                                            · have hdmeq : dmask = 12 := by simp at hhm hdm hw4 hd4; omega
                                              subst hdmeq
                                              by_cases hwm_0 : w4f < 1
                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h14_d12_w0_1_ok (by omega) hwm_0 hd4
                                              · 
                                                by_cases hwm_1 : w4f < 2
                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h14_d12_w1_2_ok (by omega) hwm_1 hd4
                                                · 
                                                  by_cases hwm_2 : w4f < 3
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h14_d12_w2_3_ok (by omega) hwm_2 hd4
                                                  · 
                                                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h14_d12_w3_4_ok (by omega) hw4 hd4
                                            · 
                                              by_cases hdm_9 : dmask < 14
                                              · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h14_d13_14_ok (by omega) hdm_9 hsub hw4 hd4
                                              · 
                                                by_cases hdm_10 : dmask < 15
                                                · have hdmeq : dmask = 14 := by simp at hhm hdm hw4 hd4; omega
                                                  subst hdmeq
                                                  by_cases hwm_0 : w4f < 1
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h14_d14_w0_1_ok (by omega) hwm_0 hd4
                                                  · 
                                                    by_cases hwm_1 : w4f < 2
                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h14_d14_w1_2_ok (by omega) hwm_1 hd4
                                                    · 
                                                      by_cases hwm_2 : w4f < 3
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h14_d14_w2_3_ok (by omega) hwm_2 hd4
                                                      · 
                                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h14_d14_w3_4_ok (by omega) hw4 hd4
                                                · 
                                                  exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h14_d15_16_ok (by omega) hdm hsub hw4 hd4
                          · 
                            have hhmeq : hmask = 15 := by simp at hhm hdm hw4 hd4; omega
                            subst hhmeq
                            by_cases hdm_0 : dmask < 1
                            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h15_d0_1_ok (by omega) hdm_0 hsub hw4 hd4
                            · 
                              by_cases hdm_1 : dmask < 2
                              · have hdmeq : dmask = 1 := by simp at hhm hdm hw4 hd4; omega
                                subst hdmeq
                                by_cases hwm_0 : w4f < 1
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d1_w0_1_ok (by omega) hwm_0 hd4
                                · 
                                  by_cases hwm_1 : w4f < 2
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d1_w1_2_ok (by omega) hwm_1 hd4
                                  · 
                                    by_cases hwm_2 : w4f < 3
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d1_w2_3_ok (by omega) hwm_2 hd4
                                    · 
                                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d1_w3_4_ok (by omega) hw4 hd4
                              · 
                                by_cases hdm_2 : dmask < 3
                                · have hdmeq : dmask = 2 := by simp at hhm hdm hw4 hd4; omega
                                  subst hdmeq
                                  by_cases hwm_0 : w4f < 1
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d2_w0_1_ok (by omega) hwm_0 hd4
                                  · 
                                    by_cases hwm_1 : w4f < 2
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d2_w1_2_ok (by omega) hwm_1 hd4
                                    · 
                                      by_cases hwm_2 : w4f < 3
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d2_w2_3_ok (by omega) hwm_2 hd4
                                      · 
                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d2_w3_4_ok (by omega) hw4 hd4
                                · 
                                  by_cases hdm_3 : dmask < 4
                                  · have hdmeq : dmask = 3 := by simp at hhm hdm hw4 hd4; omega
                                    subst hdmeq
                                    by_cases hwm_0 : w4f < 1
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d3_w0_1_ok (by omega) hwm_0 hd4
                                    · 
                                      by_cases hwm_1 : w4f < 2
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d3_w1_2_ok (by omega) hwm_1 hd4
                                      · 
                                        by_cases hwm_2 : w4f < 3
                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d3_w2_3_ok (by omega) hwm_2 hd4
                                        · 
                                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d3_w3_4_ok (by omega) hw4 hd4
                                  · 
                                    by_cases hdm_4 : dmask < 5
                                    · have hdmeq : dmask = 4 := by simp at hhm hdm hw4 hd4; omega
                                      subst hdmeq
                                      by_cases hwm_0 : w4f < 1
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d4_w0_1_ok (by omega) hwm_0 hd4
                                      · 
                                        by_cases hwm_1 : w4f < 2
                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d4_w1_2_ok (by omega) hwm_1 hd4
                                        · 
                                          by_cases hwm_2 : w4f < 3
                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d4_w2_3_ok (by omega) hwm_2 hd4
                                          · 
                                            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d4_w3_4_ok (by omega) hw4 hd4
                                    · 
                                      by_cases hdm_5 : dmask < 6
                                      · have hdmeq : dmask = 5 := by simp at hhm hdm hw4 hd4; omega
                                        subst hdmeq
                                        by_cases hwm_0 : w4f < 1
                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d5_w0_1_ok (by omega) hwm_0 hd4
                                        · 
                                          by_cases hwm_1 : w4f < 2
                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d5_w1_2_ok (by omega) hwm_1 hd4
                                          · 
                                            by_cases hwm_2 : w4f < 3
                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d5_w2_3_ok (by omega) hwm_2 hd4
                                            · 
                                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d5_w3_4_ok (by omega) hw4 hd4
                                      · 
                                        by_cases hdm_6 : dmask < 7
                                        · have hdmeq : dmask = 6 := by simp at hhm hdm hw4 hd4; omega
                                          subst hdmeq
                                          by_cases hwm_0 : w4f < 1
                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d6_w0_1_ok (by omega) hwm_0 hd4
                                          · 
                                            by_cases hwm_1 : w4f < 2
                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d6_w1_2_ok (by omega) hwm_1 hd4
                                            · 
                                              by_cases hwm_2 : w4f < 3
                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d6_w2_3_ok (by omega) hwm_2 hd4
                                              · 
                                                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d6_w3_4_ok (by omega) hw4 hd4
                                        · 
                                          by_cases hdm_7 : dmask < 8
                                          · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
                                            subst hdmeq
                                            by_cases hwm_0 : w4f < 1
                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d7_w0_1_ok (by omega) hwm_0 hd4
                                            · 
                                              by_cases hwm_1 : w4f < 2
                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d7_w1_2_ok (by omega) hwm_1 hd4
                                              · 
                                                by_cases hwm_2 : w4f < 3
                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d7_w2_3_ok (by omega) hwm_2 hd4
                                                · 
                                                  exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d7_w3_4_ok (by omega) hw4 hd4
                                          · 
                                            by_cases hdm_8 : dmask < 9
                                            · have hdmeq : dmask = 8 := by simp at hhm hdm hw4 hd4; omega
                                              subst hdmeq
                                              by_cases hwm_0 : w4f < 1
                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d8_w0_1_ok (by omega) hwm_0 hd4
                                              · 
                                                by_cases hwm_1 : w4f < 2
                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d8_w1_2_ok (by omega) hwm_1 hd4
                                                · 
                                                  by_cases hwm_2 : w4f < 3
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d8_w2_3_ok (by omega) hwm_2 hd4
                                                  · 
                                                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d8_w3_4_ok (by omega) hw4 hd4
                                            · 
                                              by_cases hdm_9 : dmask < 10
                                              · have hdmeq : dmask = 9 := by simp at hhm hdm hw4 hd4; omega
                                                subst hdmeq
                                                by_cases hwm_0 : w4f < 1
                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d9_w0_1_ok (by omega) hwm_0 hd4
                                                · 
                                                  by_cases hwm_1 : w4f < 2
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d9_w1_2_ok (by omega) hwm_1 hd4
                                                  · 
                                                    by_cases hwm_2 : w4f < 3
                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d9_w2_3_ok (by omega) hwm_2 hd4
                                                    · 
                                                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d9_w3_4_ok (by omega) hw4 hd4
                                              · 
                                                by_cases hdm_10 : dmask < 11
                                                · have hdmeq : dmask = 10 := by simp at hhm hdm hw4 hd4; omega
                                                  subst hdmeq
                                                  by_cases hwm_0 : w4f < 1
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d10_w0_1_ok (by omega) hwm_0 hd4
                                                  · 
                                                    by_cases hwm_1 : w4f < 2
                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d10_w1_2_ok (by omega) hwm_1 hd4
                                                    · 
                                                      by_cases hwm_2 : w4f < 3
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d10_w2_3_ok (by omega) hwm_2 hd4
                                                      · 
                                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d10_w3_4_ok (by omega) hw4 hd4
                                                · 
                                                  by_cases hdm_11 : dmask < 12
                                                  · have hdmeq : dmask = 11 := by simp at hhm hdm hw4 hd4; omega
                                                    subst hdmeq
                                                    by_cases hwm_0 : w4f < 1
                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d11_w0_1_ok (by omega) hwm_0 hd4
                                                    · 
                                                      by_cases hwm_1 : w4f < 2
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d11_w1_2_ok (by omega) hwm_1 hd4
                                                      · 
                                                        by_cases hwm_2 : w4f < 3
                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d11_w2_3_ok (by omega) hwm_2 hd4
                                                        · 
                                                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d11_w3_4_ok (by omega) hw4 hd4
                                                  · 
                                                    by_cases hdm_12 : dmask < 13
                                                    · have hdmeq : dmask = 12 := by simp at hhm hdm hw4 hd4; omega
                                                      subst hdmeq
                                                      by_cases hwm_0 : w4f < 1
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d12_w0_1_ok (by omega) hwm_0 hd4
                                                      · 
                                                        by_cases hwm_1 : w4f < 2
                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d12_w1_2_ok (by omega) hwm_1 hd4
                                                        · 
                                                          by_cases hwm_2 : w4f < 3
                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d12_w2_3_ok (by omega) hwm_2 hd4
                                                          · 
                                                            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d12_w3_4_ok (by omega) hw4 hd4
                                                    · 
                                                      by_cases hdm_13 : dmask < 14
                                                      · have hdmeq : dmask = 13 := by simp at hhm hdm hw4 hd4; omega
                                                        subst hdmeq
                                                        by_cases hwm_0 : w4f < 1
                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d13_w0_1_ok (by omega) hwm_0 hd4
                                                        · 
                                                          by_cases hwm_1 : w4f < 2
                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d13_w1_2_ok (by omega) hwm_1 hd4
                                                          · 
                                                            by_cases hwm_2 : w4f < 3
                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d13_w2_3_ok (by omega) hwm_2 hd4
                                                            · 
                                                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d13_w3_4_ok (by omega) hw4 hd4
                                                      · 
                                                        by_cases hdm_14 : dmask < 15
                                                        · have hdmeq : dmask = 14 := by simp at hhm hdm hw4 hd4; omega
                                                          subst hdmeq
                                                          by_cases hwm_0 : w4f < 1
                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d14_w0_1_ok (by omega) hwm_0 hd4
                                                          · 
                                                            by_cases hwm_1 : w4f < 2
                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d14_w1_2_ok (by omega) hwm_1 hd4
                                                            · 
                                                              by_cases hwm_2 : w4f < 3
                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d14_w2_3_ok (by omega) hwm_2 hd4
                                                              · 
                                                                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d14_w3_4_ok (by omega) hw4 hd4
                                                        · 
                                                          have hdmeq : dmask = 15 := by simp at hhm hdm hw4 hd4; omega
                                                          subst hdmeq
                                                          by_cases hwm_0 : w4f < 1
                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d15_w0_1_ok (by omega) hwm_0 hd4
                                                          · 
                                                            by_cases hwm_1 : w4f < 2
                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d15_w1_2_ok (by omega) hwm_1 hd4
                                                            · 
                                                              by_cases hwm_2 : w4f < 3
                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d15_w2_3_ok (by omega) hwm_2 hd4
                                                              · 
                                                                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_64_h15_d15_w3_4_ok (by omega) hw4 hd4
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
  · 
    by_cases hhm_0 : hmask < 7
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_89_h0_7_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
      subst hhmeq
      by_cases hdm_0 : dmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_89_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
      · 
        have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
        subst hdmeq
        by_cases hwm_0 : w4f < 1
        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_89_h7_d7_w0_1_ok (by omega) hwm_0 hd4
        · 
          by_cases hwm_1 : w4f < 2
          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_89_h7_d7_w1_2_ok (by omega) hwm_1 hd4
          · 
            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_89_h7_d7_w2_3_ok (by omega) hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_90_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_91_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 6
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_92_h0_6_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRange partI2_92_h6_7_ok (by omega) hhm_1 hdm hsub hw4 hd4
      · 
        have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
        subst hhmeq
        by_cases hdm_0 : dmask < 7
        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_92_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
        · 
          have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
          subst hdmeq
          by_cases hwm_0 : w4f < 1
          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_92_h7_d7_w0_1_ok (by omega) hwm_0 hd4
          · 
            by_cases hwm_1 : w4f < 2
            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_92_h7_d7_w1_2_ok (by omega) hwm_1 hd4
            · 
              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_92_h7_d7_w2_3_ok (by omega) hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 4
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_93_h0_4_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRange partI2_93_h4_7_ok (by omega) hhm_1 hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 8
        · have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
          subst hhmeq
          by_cases hdm_0 : dmask < 7
          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_93_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
          · 
            by_cases hdm_1 : dmask < 8
            · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
              subst hdmeq
              by_cases hwm_0 : w4f < 1
              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h7_d7_w0_1_ok (by omega) hwm_0 hd4
              · 
                by_cases hwm_1 : w4f < 2
                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h7_d7_w1_2_ok (by omega) hwm_1 hd4
                · 
                  by_cases hwm_2 : w4f < 3
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h7_d7_w2_3_ok (by omega) hwm_2 hd4
                  · 
                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h7_d7_w3_4_ok (by omega) hw4 hd4
            · 
              exact comboI2CertOk_of_checkPartI2CertRangeD partI2_93_h7_d8_16_ok (by omega) hdm hsub hw4 hd4
        · 
          by_cases hhm_3 : hmask < 11
          · exact comboI2CertOk_of_checkPartI2CertRange partI2_93_h8_11_ok (by omega) hhm_3 hdm hsub hw4 hd4
          · 
            by_cases hhm_4 : hmask < 12
            · have hhmeq : hmask = 11 := by simp at hhm hdm hw4 hd4; omega
              subst hhmeq
              by_cases hdm_0 : dmask < 11
              · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_93_h11_d0_11_ok (by omega) hdm_0 hsub hw4 hd4
              · 
                by_cases hdm_1 : dmask < 12
                · have hdmeq : dmask = 11 := by simp at hhm hdm hw4 hd4; omega
                  subst hdmeq
                  by_cases hwm_0 : w4f < 1
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h11_d11_w0_1_ok (by omega) hwm_0 hd4
                  · 
                    by_cases hwm_1 : w4f < 2
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h11_d11_w1_2_ok (by omega) hwm_1 hd4
                    · 
                      by_cases hwm_2 : w4f < 3
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h11_d11_w2_3_ok (by omega) hwm_2 hd4
                      · 
                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h11_d11_w3_4_ok (by omega) hw4 hd4
                · 
                  exact comboI2CertOk_of_checkPartI2CertRangeD partI2_93_h11_d12_16_ok (by omega) hdm hsub hw4 hd4
            · 
              by_cases hhm_5 : hmask < 13
              · exact comboI2CertOk_of_checkPartI2CertRange partI2_93_h12_13_ok (by omega) hhm_5 hdm hsub hw4 hd4
              · 
                by_cases hhm_6 : hmask < 14
                · have hhmeq : hmask = 13 := by simp at hhm hdm hw4 hd4; omega
                  subst hhmeq
                  by_cases hdm_0 : dmask < 13
                  · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_93_h13_d0_13_ok (by omega) hdm_0 hsub hw4 hd4
                  · 
                    by_cases hdm_1 : dmask < 14
                    · have hdmeq : dmask = 13 := by simp at hhm hdm hw4 hd4; omega
                      subst hdmeq
                      by_cases hwm_0 : w4f < 1
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h13_d13_w0_1_ok (by omega) hwm_0 hd4
                      · 
                        by_cases hwm_1 : w4f < 2
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h13_d13_w1_2_ok (by omega) hwm_1 hd4
                        · 
                          by_cases hwm_2 : w4f < 3
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h13_d13_w2_3_ok (by omega) hwm_2 hd4
                          · 
                            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h13_d13_w3_4_ok (by omega) hw4 hd4
                    · 
                      exact comboI2CertOk_of_checkPartI2CertRangeD partI2_93_h13_d14_16_ok (by omega) hdm hsub hw4 hd4
                · 
                  by_cases hhm_7 : hmask < 15
                  · have hhmeq : hmask = 14 := by simp at hhm hdm hw4 hd4; omega
                    subst hhmeq
                    by_cases hdm_0 : dmask < 12
                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_93_h14_d0_12_ok (by omega) hdm_0 hsub hw4 hd4
                    · 
                      by_cases hdm_1 : dmask < 14
                      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_93_h14_d12_14_ok (by omega) hdm_1 hsub hw4 hd4
                      · 
                        by_cases hdm_2 : dmask < 15
                        · have hdmeq : dmask = 14 := by simp at hhm hdm hw4 hd4; omega
                          subst hdmeq
                          by_cases hwm_0 : w4f < 1
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h14_d14_w0_1_ok (by omega) hwm_0 hd4
                          · 
                            by_cases hwm_1 : w4f < 2
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h14_d14_w1_2_ok (by omega) hwm_1 hd4
                            · 
                              by_cases hwm_2 : w4f < 3
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h14_d14_w2_3_ok (by omega) hwm_2 hd4
                              · 
                                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h14_d14_w3_4_ok (by omega) hw4 hd4
                        · 
                          exact comboI2CertOk_of_checkPartI2CertRangeD partI2_93_h14_d15_16_ok (by omega) hdm hsub hw4 hd4
                  · 
                    have hhmeq : hmask = 15 := by simp at hhm hdm hw4 hd4; omega
                    subst hhmeq
                    by_cases hdm_0 : dmask < 7
                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_93_h15_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
                    · 
                      by_cases hdm_1 : dmask < 8
                      · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
                        subst hdmeq
                        by_cases hwm_0 : w4f < 1
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h15_d7_w0_1_ok (by omega) hwm_0 hd4
                        · 
                          by_cases hwm_1 : w4f < 2
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h15_d7_w1_2_ok (by omega) hwm_1 hd4
                          · 
                            by_cases hwm_2 : w4f < 3
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h15_d7_w2_3_ok (by omega) hwm_2 hd4
                            · 
                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h15_d7_w3_4_ok (by omega) hw4 hd4
                      · 
                        by_cases hdm_2 : dmask < 11
                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_93_h15_d8_11_ok (by omega) hdm_2 hsub hw4 hd4
                        · 
                          by_cases hdm_3 : dmask < 12
                          · have hdmeq : dmask = 11 := by simp at hhm hdm hw4 hd4; omega
                            subst hdmeq
                            by_cases hwm_0 : w4f < 1
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h15_d11_w0_1_ok (by omega) hwm_0 hd4
                            · 
                              by_cases hwm_1 : w4f < 2
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h15_d11_w1_2_ok (by omega) hwm_1 hd4
                              · 
                                by_cases hwm_2 : w4f < 3
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h15_d11_w2_3_ok (by omega) hwm_2 hd4
                                · 
                                  exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h15_d11_w3_4_ok (by omega) hw4 hd4
                          · 
                            by_cases hdm_4 : dmask < 13
                            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_93_h15_d12_13_ok (by omega) hdm_4 hsub hw4 hd4
                            · 
                              by_cases hdm_5 : dmask < 14
                              · have hdmeq : dmask = 13 := by simp at hhm hdm hw4 hd4; omega
                                subst hdmeq
                                by_cases hwm_0 : w4f < 1
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h15_d13_w0_1_ok (by omega) hwm_0 hd4
                                · 
                                  by_cases hwm_1 : w4f < 2
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h15_d13_w1_2_ok (by omega) hwm_1 hd4
                                  · 
                                    by_cases hwm_2 : w4f < 3
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h15_d13_w2_3_ok (by omega) hwm_2 hd4
                                    · 
                                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h15_d13_w3_4_ok (by omega) hw4 hd4
                              · 
                                by_cases hdm_6 : dmask < 15
                                · have hdmeq : dmask = 14 := by simp at hhm hdm hw4 hd4; omega
                                  subst hdmeq
                                  by_cases hwm_0 : w4f < 1
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h15_d14_w0_1_ok (by omega) hwm_0 hd4
                                  · 
                                    by_cases hwm_1 : w4f < 2
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h15_d14_w1_2_ok (by omega) hwm_1 hd4
                                    · 
                                      by_cases hwm_2 : w4f < 3
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h15_d14_w2_3_ok (by omega) hwm_2 hd4
                                      · 
                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h15_d14_w3_4_ok (by omega) hw4 hd4
                                · 
                                  have hdmeq : dmask = 15 := by simp at hhm hdm hw4 hd4; omega
                                  subst hdmeq
                                  by_cases hwm_0 : w4f < 1
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h15_d15_w0_1_ok (by omega) hwm_0 hd4
                                  · 
                                    by_cases hwm_1 : w4f < 2
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h15_d15_w1_2_ok (by omega) hwm_1 hd4
                                    · 
                                      by_cases hwm_2 : w4f < 3
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h15_d15_w2_3_ok (by omega) hwm_2 hd4
                                      · 
                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_93_h15_d15_w3_4_ok (by omega) hw4 hd4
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
  · 
    exact comboI2CertOk_of_checkPartI2CertRange partI2_107_h0_8_ok (by omega) hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_108_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 6
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_109_h0_6_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRange partI2_109_h6_7_ok (by omega) hhm_1 hdm hsub hw4 hd4
      · 
        have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
        subst hhmeq
        by_cases hdm_0 : dmask < 7
        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_109_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
        · 
          exact comboI2CertOk_of_checkPartI2CertRangeD partI2_109_h7_d7_8_ok (by omega) hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 4
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_110_h0_4_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRange partI2_110_h4_7_ok (by omega) hhm_1 hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 8
        · have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
          subst hhmeq
          by_cases hdm_0 : dmask < 7
          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_110_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
          · 
            by_cases hdm_1 : dmask < 8
            · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
              subst hdmeq
              by_cases hwm_0 : w4f < 1
              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_110_h7_d7_w0_1_ok (by omega) hwm_0 hd4
              · 
                by_cases hwm_1 : w4f < 2
                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_110_h7_d7_w1_2_ok (by omega) hwm_1 hd4
                · 
                  by_cases hwm_2 : w4f < 3
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_110_h7_d7_w2_3_ok (by omega) hwm_2 hd4
                  · 
                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_110_h7_d7_w3_4_ok (by omega) hw4 hd4
            · 
              exact comboI2CertOk_of_checkPartI2CertRangeD partI2_110_h7_d8_16_ok (by omega) hdm hsub hw4 hd4
        · 
          by_cases hhm_3 : hmask < 12
          · exact comboI2CertOk_of_checkPartI2CertRange partI2_110_h8_12_ok (by omega) hhm_3 hdm hsub hw4 hd4
          · 
            by_cases hhm_4 : hmask < 13
            · exact comboI2CertOk_of_checkPartI2CertRange partI2_110_h12_13_ok (by omega) hhm_4 hdm hsub hw4 hd4
            · 
              by_cases hhm_5 : hmask < 14
              · have hhmeq : hmask = 13 := by simp at hhm hdm hw4 hd4; omega
                subst hhmeq
                by_cases hdm_0 : dmask < 13
                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_110_h13_d0_13_ok (by omega) hdm_0 hsub hw4 hd4
                · 
                  by_cases hdm_1 : dmask < 14
                  · have hdmeq : dmask = 13 := by simp at hhm hdm hw4 hd4; omega
                    subst hdmeq
                    by_cases hwm_0 : w4f < 1
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_110_h13_d13_w0_1_ok (by omega) hwm_0 hd4
                    · 
                      by_cases hwm_1 : w4f < 2
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_110_h13_d13_w1_2_ok (by omega) hwm_1 hd4
                      · 
                        by_cases hwm_2 : w4f < 3
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_110_h13_d13_w2_3_ok (by omega) hwm_2 hd4
                        · 
                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_110_h13_d13_w3_4_ok (by omega) hw4 hd4
                  · 
                    exact comboI2CertOk_of_checkPartI2CertRangeD partI2_110_h13_d14_16_ok (by omega) hdm hsub hw4 hd4
              · 
                by_cases hhm_6 : hmask < 15
                · have hhmeq : hmask = 14 := by simp at hhm hdm hw4 hd4; omega
                  subst hhmeq
                  by_cases hdm_0 : dmask < 14
                  · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_110_h14_d0_14_ok (by omega) hdm_0 hsub hw4 hd4
                  · 
                    exact comboI2CertOk_of_checkPartI2CertRangeD partI2_110_h14_d14_16_ok (by omega) hdm hsub hw4 hd4
                · 
                  have hhmeq : hmask = 15 := by simp at hhm hdm hw4 hd4; omega
                  subst hhmeq
                  by_cases hdm_0 : dmask < 7
                  · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_110_h15_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
                  · 
                    by_cases hdm_1 : dmask < 8
                    · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
                      subst hdmeq
                      by_cases hwm_0 : w4f < 1
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_110_h15_d7_w0_1_ok (by omega) hwm_0 hd4
                      · 
                        by_cases hwm_1 : w4f < 2
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_110_h15_d7_w1_2_ok (by omega) hwm_1 hd4
                        · 
                          by_cases hwm_2 : w4f < 3
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_110_h15_d7_w2_3_ok (by omega) hwm_2 hd4
                          · 
                            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_110_h15_d7_w3_4_ok (by omega) hw4 hd4
                    · 
                      by_cases hdm_2 : dmask < 13
                      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_110_h15_d8_13_ok (by omega) hdm_2 hsub hw4 hd4
                      · 
                        by_cases hdm_3 : dmask < 14
                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_110_h15_d13_14_ok (by omega) hdm_3 hsub hw4 hd4
                        · 
                          by_cases hdm_4 : dmask < 15
                          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_110_h15_d14_15_ok (by omega) hdm_4 hsub hw4 hd4
                          · 
                            have hdmeq : dmask = 15 := by simp at hhm hdm hw4 hd4; omega
                            subst hdmeq
                            by_cases hwm_0 : w4f < 1
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_110_h15_d15_w0_1_ok (by omega) hwm_0 hd4
                            · 
                              by_cases hwm_1 : w4f < 2
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_110_h15_d15_w1_2_ok (by omega) hwm_1 hd4
                              · 
                                by_cases hwm_2 : w4f < 3
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_110_h15_d15_w2_3_ok (by omega) hwm_2 hd4
                                · 
                                  exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_110_h15_d15_w3_4_ok (by omega) hw4 hd4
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
  · 
    by_cases hhm_0 : hmask < 3
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_116_h0_3_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      exact comboI2CertOk_of_checkPartI2CertRange partI2_116_h3_4_ok (by omega) hhm hdm hsub hw4 hd4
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
  · 
    by_cases hhm_0 : hmask < 7
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_123_h0_7_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
      subst hhmeq
      by_cases hdm_0 : dmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_123_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
      · 
        have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
        subst hdmeq
        by_cases hwm_0 : w4f < 1
        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_123_h7_d7_w0_1_ok (by omega) hwm_0 hd4
        · 
          by_cases hwm_1 : w4f < 2
          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_123_h7_d7_w1_2_ok (by omega) hwm_1 hd4
          · 
            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_123_h7_d7_w2_3_ok (by omega) hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_124_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_125_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 6
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_126_h0_6_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRange partI2_126_h6_7_ok (by omega) hhm_1 hdm hsub hw4 hd4
      · 
        have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
        subst hhmeq
        by_cases hdm_0 : dmask < 6
        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_126_h7_d0_6_ok (by omega) hdm_0 hsub hw4 hd4
        · 
          by_cases hdm_1 : dmask < 7
          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_126_h7_d6_7_ok (by omega) hdm_1 hsub hw4 hd4
          · 
            have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
            subst hdmeq
            by_cases hwm_0 : w4f < 1
            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_126_h7_d7_w0_1_ok (by omega) hwm_0 hd4
            · 
              by_cases hwm_1 : w4f < 2
              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_126_h7_d7_w1_2_ok (by omega) hwm_1 hd4
              · 
                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_126_h7_d7_w2_3_ok (by omega) hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 4
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_127_h0_4_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRange partI2_127_h4_7_ok (by omega) hhm_1 hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 8
        · have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
          subst hhmeq
          by_cases hdm_0 : dmask < 7
          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_127_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
          · 
            by_cases hdm_1 : dmask < 8
            · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
              subst hdmeq
              by_cases hwm_0 : w4f < 1
              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h7_d7_w0_1_ok (by omega) hwm_0 hd4
              · 
                by_cases hwm_1 : w4f < 2
                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h7_d7_w1_2_ok (by omega) hwm_1 hd4
                · 
                  by_cases hwm_2 : w4f < 3
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h7_d7_w2_3_ok (by omega) hwm_2 hd4
                  · 
                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h7_d7_w3_4_ok (by omega) hw4 hd4
            · 
              exact comboI2CertOk_of_checkPartI2CertRangeD partI2_127_h7_d8_16_ok (by omega) hdm hsub hw4 hd4
        · 
          by_cases hhm_3 : hmask < 11
          · exact comboI2CertOk_of_checkPartI2CertRange partI2_127_h8_11_ok (by omega) hhm_3 hdm hsub hw4 hd4
          · 
            by_cases hhm_4 : hmask < 12
            · have hhmeq : hmask = 11 := by simp at hhm hdm hw4 hd4; omega
              subst hhmeq
              by_cases hdm_0 : dmask < 11
              · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_127_h11_d0_11_ok (by omega) hdm_0 hsub hw4 hd4
              · 
                by_cases hdm_1 : dmask < 12
                · have hdmeq : dmask = 11 := by simp at hhm hdm hw4 hd4; omega
                  subst hdmeq
                  by_cases hwm_0 : w4f < 1
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h11_d11_w0_1_ok (by omega) hwm_0 hd4
                  · 
                    by_cases hwm_1 : w4f < 2
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h11_d11_w1_2_ok (by omega) hwm_1 hd4
                    · 
                      by_cases hwm_2 : w4f < 3
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h11_d11_w2_3_ok (by omega) hwm_2 hd4
                      · 
                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h11_d11_w3_4_ok (by omega) hw4 hd4
                · 
                  exact comboI2CertOk_of_checkPartI2CertRangeD partI2_127_h11_d12_16_ok (by omega) hdm hsub hw4 hd4
            · 
              by_cases hhm_5 : hmask < 13
              · exact comboI2CertOk_of_checkPartI2CertRange partI2_127_h12_13_ok (by omega) hhm_5 hdm hsub hw4 hd4
              · 
                by_cases hhm_6 : hmask < 14
                · have hhmeq : hmask = 13 := by simp at hhm hdm hw4 hd4; omega
                  subst hhmeq
                  by_cases hdm_0 : dmask < 13
                  · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_127_h13_d0_13_ok (by omega) hdm_0 hsub hw4 hd4
                  · 
                    by_cases hdm_1 : dmask < 14
                    · have hdmeq : dmask = 13 := by simp at hhm hdm hw4 hd4; omega
                      subst hdmeq
                      by_cases hwm_0 : w4f < 1
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h13_d13_w0_1_ok (by omega) hwm_0 hd4
                      · 
                        by_cases hwm_1 : w4f < 2
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h13_d13_w1_2_ok (by omega) hwm_1 hd4
                        · 
                          by_cases hwm_2 : w4f < 3
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h13_d13_w2_3_ok (by omega) hwm_2 hd4
                          · 
                            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h13_d13_w3_4_ok (by omega) hw4 hd4
                    · 
                      exact comboI2CertOk_of_checkPartI2CertRangeD partI2_127_h13_d14_16_ok (by omega) hdm hsub hw4 hd4
                · 
                  by_cases hhm_7 : hmask < 15
                  · have hhmeq : hmask = 14 := by simp at hhm hdm hw4 hd4; omega
                    subst hhmeq
                    by_cases hdm_0 : dmask < 14
                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_127_h14_d0_14_ok (by omega) hdm_0 hsub hw4 hd4
                    · 
                      by_cases hdm_1 : dmask < 15
                      · have hdmeq : dmask = 14 := by simp at hhm hdm hw4 hd4; omega
                        subst hdmeq
                        by_cases hwm_0 : w4f < 1
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h14_d14_w0_1_ok (by omega) hwm_0 hd4
                        · 
                          by_cases hwm_1 : w4f < 2
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h14_d14_w1_2_ok (by omega) hwm_1 hd4
                          · 
                            by_cases hwm_2 : w4f < 3
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h14_d14_w2_3_ok (by omega) hwm_2 hd4
                            · 
                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h14_d14_w3_4_ok (by omega) hw4 hd4
                      · 
                        exact comboI2CertOk_of_checkPartI2CertRangeD partI2_127_h14_d15_16_ok (by omega) hdm hsub hw4 hd4
                  · 
                    have hhmeq : hmask = 15 := by simp at hhm hdm hw4 hd4; omega
                    subst hhmeq
                    by_cases hdm_0 : dmask < 7
                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_127_h15_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
                    · 
                      by_cases hdm_1 : dmask < 8
                      · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
                        subst hdmeq
                        by_cases hwm_0 : w4f < 1
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h15_d7_w0_1_ok (by omega) hwm_0 hd4
                        · 
                          by_cases hwm_1 : w4f < 2
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h15_d7_w1_2_ok (by omega) hwm_1 hd4
                          · 
                            by_cases hwm_2 : w4f < 3
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h15_d7_w2_3_ok (by omega) hwm_2 hd4
                            · 
                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h15_d7_w3_4_ok (by omega) hw4 hd4
                      · 
                        by_cases hdm_2 : dmask < 11
                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_127_h15_d8_11_ok (by omega) hdm_2 hsub hw4 hd4
                        · 
                          by_cases hdm_3 : dmask < 12
                          · have hdmeq : dmask = 11 := by simp at hhm hdm hw4 hd4; omega
                            subst hdmeq
                            by_cases hwm_0 : w4f < 1
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h15_d11_w0_1_ok (by omega) hwm_0 hd4
                            · 
                              by_cases hwm_1 : w4f < 2
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h15_d11_w1_2_ok (by omega) hwm_1 hd4
                              · 
                                by_cases hwm_2 : w4f < 3
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h15_d11_w2_3_ok (by omega) hwm_2 hd4
                                · 
                                  exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h15_d11_w3_4_ok (by omega) hw4 hd4
                          · 
                            by_cases hdm_4 : dmask < 13
                            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_127_h15_d12_13_ok (by omega) hdm_4 hsub hw4 hd4
                            · 
                              by_cases hdm_5 : dmask < 14
                              · have hdmeq : dmask = 13 := by simp at hhm hdm hw4 hd4; omega
                                subst hdmeq
                                by_cases hwm_0 : w4f < 1
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h15_d13_w0_1_ok (by omega) hwm_0 hd4
                                · 
                                  by_cases hwm_1 : w4f < 2
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h15_d13_w1_2_ok (by omega) hwm_1 hd4
                                  · 
                                    by_cases hwm_2 : w4f < 3
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h15_d13_w2_3_ok (by omega) hwm_2 hd4
                                    · 
                                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h15_d13_w3_4_ok (by omega) hw4 hd4
                              · 
                                by_cases hdm_6 : dmask < 15
                                · have hdmeq : dmask = 14 := by simp at hhm hdm hw4 hd4; omega
                                  subst hdmeq
                                  by_cases hwm_0 : w4f < 1
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h15_d14_w0_1_ok (by omega) hwm_0 hd4
                                  · 
                                    by_cases hwm_1 : w4f < 2
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h15_d14_w1_2_ok (by omega) hwm_1 hd4
                                    · 
                                      by_cases hwm_2 : w4f < 3
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h15_d14_w2_3_ok (by omega) hwm_2 hd4
                                      · 
                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h15_d14_w3_4_ok (by omega) hw4 hd4
                                · 
                                  have hdmeq : dmask = 15 := by simp at hhm hdm hw4 hd4; omega
                                  subst hdmeq
                                  by_cases hwm_0 : w4f < 1
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h15_d15_w0_1_ok (by omega) hwm_0 hd4
                                  · 
                                    by_cases hwm_1 : w4f < 2
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h15_d15_w1_2_ok (by omega) hwm_1 hd4
                                    · 
                                      by_cases hwm_2 : w4f < 3
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h15_d15_w2_3_ok (by omega) hwm_2 hd4
                                      · 
                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_127_h15_d15_w3_4_ok (by omega) hw4 hd4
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
  · 
    by_cases hhm_0 : hmask < 7
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_143_h0_7_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      exact comboI2CertOk_of_checkPartI2CertRange partI2_143_h7_8_ok (by omega) hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 4
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_144_h0_4_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRange partI2_144_h4_7_ok (by omega) hhm_1 hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 8
        · have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
          subst hhmeq
          by_cases hdm_0 : dmask < 7
          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_144_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
          · 
            by_cases hdm_1 : dmask < 8
            · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
              subst hdmeq
              by_cases hwm_0 : w4f < 1
              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_144_h7_d7_w0_1_ok (by omega) hwm_0 hd4
              · 
                by_cases hwm_1 : w4f < 2
                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_144_h7_d7_w1_2_ok (by omega) hwm_1 hd4
                · 
                  by_cases hwm_2 : w4f < 3
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_144_h7_d7_w2_3_ok (by omega) hwm_2 hd4
                  · 
                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_144_h7_d7_w3_4_ok (by omega) hw4 hd4
            · 
              exact comboI2CertOk_of_checkPartI2CertRangeD partI2_144_h7_d8_16_ok (by omega) hdm hsub hw4 hd4
        · 
          by_cases hhm_3 : hmask < 12
          · exact comboI2CertOk_of_checkPartI2CertRange partI2_144_h8_12_ok (by omega) hhm_3 hdm hsub hw4 hd4
          · 
            by_cases hhm_4 : hmask < 14
            · exact comboI2CertOk_of_checkPartI2CertRange partI2_144_h12_14_ok (by omega) hhm_4 hdm hsub hw4 hd4
            · 
              by_cases hhm_5 : hmask < 15
              · exact comboI2CertOk_of_checkPartI2CertRange partI2_144_h14_15_ok (by omega) hhm_5 hdm hsub hw4 hd4
              · 
                have hhmeq : hmask = 15 := by simp at hhm hdm hw4 hd4; omega
                subst hhmeq
                by_cases hdm_0 : dmask < 7
                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_144_h15_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
                · 
                  by_cases hdm_1 : dmask < 8
                  · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
                    subst hdmeq
                    by_cases hwm_0 : w4f < 1
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_144_h15_d7_w0_1_ok (by omega) hwm_0 hd4
                    · 
                      by_cases hwm_1 : w4f < 2
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_144_h15_d7_w1_2_ok (by omega) hwm_1 hd4
                      · 
                        by_cases hwm_2 : w4f < 3
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_144_h15_d7_w2_3_ok (by omega) hwm_2 hd4
                        · 
                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_144_h15_d7_w3_4_ok (by omega) hw4 hd4
                  · 
                    by_cases hdm_2 : dmask < 14
                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_144_h15_d8_14_ok (by omega) hdm_2 hsub hw4 hd4
                    · 
                      by_cases hdm_3 : dmask < 15
                      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_144_h15_d14_15_ok (by omega) hdm_3 hsub hw4 hd4
                      · 
                        have hdmeq : dmask = 15 := by simp at hhm hdm hw4 hd4; omega
                        subst hdmeq
                        by_cases hwm_0 : w4f < 1
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_144_h15_d15_w0_1_ok (by omega) hwm_0 hd4
                        · 
                          by_cases hwm_1 : w4f < 2
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_144_h15_d15_w1_2_ok (by omega) hwm_1 hd4
                          · 
                            by_cases hwm_2 : w4f < 3
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_144_h15_d15_w2_3_ok (by omega) hwm_2 hd4
                            · 
                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_144_h15_d15_w3_4_ok (by omega) hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_145_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    exact comboI2CertOk_of_checkPartI2CertRange partI2_146_h0_8_ok (by omega) hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_147_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_148_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 4
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_149_h0_4_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRange partI2_149_h4_7_ok (by omega) hhm_1 hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 8
        · have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
          subst hhmeq
          by_cases hdm_0 : dmask < 7
          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_149_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
          · 
            by_cases hdm_1 : dmask < 8
            · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
              subst hdmeq
              by_cases hwm_0 : w4f < 1
              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_149_h7_d7_w0_1_ok (by omega) hwm_0 hd4
              · 
                by_cases hwm_1 : w4f < 2
                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_149_h7_d7_w1_2_ok (by omega) hwm_1 hd4
                · 
                  by_cases hwm_2 : w4f < 3
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_149_h7_d7_w2_3_ok (by omega) hwm_2 hd4
                  · 
                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_149_h7_d7_w3_4_ok (by omega) hw4 hd4
            · 
              exact comboI2CertOk_of_checkPartI2CertRangeD partI2_149_h7_d8_16_ok (by omega) hdm hsub hw4 hd4
        · 
          by_cases hhm_3 : hmask < 12
          · exact comboI2CertOk_of_checkPartI2CertRange partI2_149_h8_12_ok (by omega) hhm_3 hdm hsub hw4 hd4
          · 
            by_cases hhm_4 : hmask < 13
            · exact comboI2CertOk_of_checkPartI2CertRange partI2_149_h12_13_ok (by omega) hhm_4 hdm hsub hw4 hd4
            · 
              by_cases hhm_5 : hmask < 14
              · have hhmeq : hmask = 13 := by simp at hhm hdm hw4 hd4; omega
                subst hhmeq
                by_cases hdm_0 : dmask < 13
                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_149_h13_d0_13_ok (by omega) hdm_0 hsub hw4 hd4
                · 
                  by_cases hdm_1 : dmask < 14
                  · have hdmeq : dmask = 13 := by simp at hhm hdm hw4 hd4; omega
                    subst hdmeq
                    by_cases hwm_0 : w4f < 1
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_149_h13_d13_w0_1_ok (by omega) hwm_0 hd4
                    · 
                      by_cases hwm_1 : w4f < 2
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_149_h13_d13_w1_2_ok (by omega) hwm_1 hd4
                      · 
                        by_cases hwm_2 : w4f < 3
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_149_h13_d13_w2_3_ok (by omega) hwm_2 hd4
                        · 
                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_149_h13_d13_w3_4_ok (by omega) hw4 hd4
                  · 
                    exact comboI2CertOk_of_checkPartI2CertRangeD partI2_149_h13_d14_16_ok (by omega) hdm hsub hw4 hd4
              · 
                by_cases hhm_6 : hmask < 15
                · have hhmeq : hmask = 14 := by simp at hhm hdm hw4 hd4; omega
                  subst hhmeq
                  by_cases hdm_0 : dmask < 14
                  · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_149_h14_d0_14_ok (by omega) hdm_0 hsub hw4 hd4
                  · 
                    exact comboI2CertOk_of_checkPartI2CertRangeD partI2_149_h14_d14_16_ok (by omega) hdm hsub hw4 hd4
                · 
                  have hhmeq : hmask = 15 := by simp at hhm hdm hw4 hd4; omega
                  subst hhmeq
                  by_cases hdm_0 : dmask < 7
                  · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_149_h15_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
                  · 
                    by_cases hdm_1 : dmask < 8
                    · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
                      subst hdmeq
                      by_cases hwm_0 : w4f < 1
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_149_h15_d7_w0_1_ok (by omega) hwm_0 hd4
                      · 
                        by_cases hwm_1 : w4f < 2
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_149_h15_d7_w1_2_ok (by omega) hwm_1 hd4
                        · 
                          by_cases hwm_2 : w4f < 3
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_149_h15_d7_w2_3_ok (by omega) hwm_2 hd4
                          · 
                            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_149_h15_d7_w3_4_ok (by omega) hw4 hd4
                    · 
                      by_cases hdm_2 : dmask < 13
                      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_149_h15_d8_13_ok (by omega) hdm_2 hsub hw4 hd4
                      · 
                        by_cases hdm_3 : dmask < 14
                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_149_h15_d13_14_ok (by omega) hdm_3 hsub hw4 hd4
                        · 
                          by_cases hdm_4 : dmask < 15
                          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_149_h15_d14_15_ok (by omega) hdm_4 hsub hw4 hd4
                          · 
                            have hdmeq : dmask = 15 := by simp at hhm hdm hw4 hd4; omega
                            subst hdmeq
                            by_cases hwm_0 : w4f < 1
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_149_h15_d15_w0_1_ok (by omega) hwm_0 hd4
                            · 
                              by_cases hwm_1 : w4f < 2
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_149_h15_d15_w1_2_ok (by omega) hwm_1 hd4
                              · 
                                by_cases hwm_2 : w4f < 3
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_149_h15_d15_w2_3_ok (by omega) hwm_2 hd4
                                · 
                                  exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_149_h15_d15_w3_4_ok (by omega) hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 7
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_150_h0_7_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
      subst hhmeq
      by_cases hdm_0 : dmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_150_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
      · 
        have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
        subst hdmeq
        by_cases hwm_0 : w4f < 1
        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_150_h7_d7_w0_1_ok (by omega) hwm_0 hd4
        · 
          by_cases hwm_1 : w4f < 2
          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_150_h7_d7_w1_2_ok (by omega) hwm_1 hd4
          · 
            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_150_h7_d7_w2_3_ok (by omega) hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 5
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_151_h0_5_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRange partI2_151_h5_7_ok (by omega) hhm_1 hdm hsub hw4 hd4
      · 
        have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
        subst hhmeq
        by_cases hdm_0 : dmask < 7
        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_151_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
        · 
          have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
          subst hdmeq
          by_cases hwm_0 : w4f < 1
          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_151_h7_d7_w0_1_ok (by omega) hwm_0 hd4
          · 
            by_cases hwm_1 : w4f < 2
            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_151_h7_d7_w1_2_ok (by omega) hwm_1 hd4
            · 
              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_151_h7_d7_w2_3_ok (by omega) hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_152_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_153_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 4
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_154_h0_4_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRange partI2_154_h4_7_ok (by omega) hhm_1 hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 8
        · have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
          subst hhmeq
          by_cases hdm_0 : dmask < 7
          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_154_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
          · 
            by_cases hdm_1 : dmask < 8
            · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
              subst hdmeq
              by_cases hwm_0 : w4f < 1
              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h7_d7_w0_1_ok (by omega) hwm_0 hd4
              · 
                by_cases hwm_1 : w4f < 2
                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h7_d7_w1_2_ok (by omega) hwm_1 hd4
                · 
                  by_cases hwm_2 : w4f < 3
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h7_d7_w2_3_ok (by omega) hwm_2 hd4
                  · 
                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h7_d7_w3_4_ok (by omega) hw4 hd4
            · 
              exact comboI2CertOk_of_checkPartI2CertRangeD partI2_154_h7_d8_16_ok (by omega) hdm hsub hw4 hd4
        · 
          by_cases hhm_3 : hmask < 11
          · exact comboI2CertOk_of_checkPartI2CertRange partI2_154_h8_11_ok (by omega) hhm_3 hdm hsub hw4 hd4
          · 
            by_cases hhm_4 : hmask < 12
            · have hhmeq : hmask = 11 := by simp at hhm hdm hw4 hd4; omega
              subst hhmeq
              by_cases hdm_0 : dmask < 11
              · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_154_h11_d0_11_ok (by omega) hdm_0 hsub hw4 hd4
              · 
                by_cases hdm_1 : dmask < 12
                · have hdmeq : dmask = 11 := by simp at hhm hdm hw4 hd4; omega
                  subst hdmeq
                  by_cases hwm_0 : w4f < 1
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h11_d11_w0_1_ok (by omega) hwm_0 hd4
                  · 
                    by_cases hwm_1 : w4f < 2
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h11_d11_w1_2_ok (by omega) hwm_1 hd4
                    · 
                      by_cases hwm_2 : w4f < 3
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h11_d11_w2_3_ok (by omega) hwm_2 hd4
                      · 
                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h11_d11_w3_4_ok (by omega) hw4 hd4
                · 
                  exact comboI2CertOk_of_checkPartI2CertRangeD partI2_154_h11_d12_16_ok (by omega) hdm hsub hw4 hd4
            · 
              by_cases hhm_5 : hmask < 13
              · exact comboI2CertOk_of_checkPartI2CertRange partI2_154_h12_13_ok (by omega) hhm_5 hdm hsub hw4 hd4
              · 
                by_cases hhm_6 : hmask < 14
                · have hhmeq : hmask = 13 := by simp at hhm hdm hw4 hd4; omega
                  subst hhmeq
                  by_cases hdm_0 : dmask < 13
                  · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_154_h13_d0_13_ok (by omega) hdm_0 hsub hw4 hd4
                  · 
                    by_cases hdm_1 : dmask < 14
                    · have hdmeq : dmask = 13 := by simp at hhm hdm hw4 hd4; omega
                      subst hdmeq
                      by_cases hwm_0 : w4f < 1
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h13_d13_w0_1_ok (by omega) hwm_0 hd4
                      · 
                        by_cases hwm_1 : w4f < 2
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h13_d13_w1_2_ok (by omega) hwm_1 hd4
                        · 
                          by_cases hwm_2 : w4f < 3
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h13_d13_w2_3_ok (by omega) hwm_2 hd4
                          · 
                            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h13_d13_w3_4_ok (by omega) hw4 hd4
                    · 
                      exact comboI2CertOk_of_checkPartI2CertRangeD partI2_154_h13_d14_16_ok (by omega) hdm hsub hw4 hd4
                · 
                  by_cases hhm_7 : hmask < 15
                  · have hhmeq : hmask = 14 := by simp at hhm hdm hw4 hd4; omega
                    subst hhmeq
                    by_cases hdm_0 : dmask < 14
                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_154_h14_d0_14_ok (by omega) hdm_0 hsub hw4 hd4
                    · 
                      by_cases hdm_1 : dmask < 15
                      · have hdmeq : dmask = 14 := by simp at hhm hdm hw4 hd4; omega
                        subst hdmeq
                        by_cases hwm_0 : w4f < 1
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h14_d14_w0_1_ok (by omega) hwm_0 hd4
                        · 
                          by_cases hwm_1 : w4f < 2
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h14_d14_w1_2_ok (by omega) hwm_1 hd4
                          · 
                            by_cases hwm_2 : w4f < 3
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h14_d14_w2_3_ok (by omega) hwm_2 hd4
                            · 
                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h14_d14_w3_4_ok (by omega) hw4 hd4
                      · 
                        exact comboI2CertOk_of_checkPartI2CertRangeD partI2_154_h14_d15_16_ok (by omega) hdm hsub hw4 hd4
                  · 
                    have hhmeq : hmask = 15 := by simp at hhm hdm hw4 hd4; omega
                    subst hhmeq
                    by_cases hdm_0 : dmask < 7
                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_154_h15_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
                    · 
                      by_cases hdm_1 : dmask < 8
                      · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
                        subst hdmeq
                        by_cases hwm_0 : w4f < 1
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h15_d7_w0_1_ok (by omega) hwm_0 hd4
                        · 
                          by_cases hwm_1 : w4f < 2
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h15_d7_w1_2_ok (by omega) hwm_1 hd4
                          · 
                            by_cases hwm_2 : w4f < 3
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h15_d7_w2_3_ok (by omega) hwm_2 hd4
                            · 
                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h15_d7_w3_4_ok (by omega) hw4 hd4
                      · 
                        by_cases hdm_2 : dmask < 11
                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_154_h15_d8_11_ok (by omega) hdm_2 hsub hw4 hd4
                        · 
                          by_cases hdm_3 : dmask < 12
                          · have hdmeq : dmask = 11 := by simp at hhm hdm hw4 hd4; omega
                            subst hdmeq
                            by_cases hwm_0 : w4f < 1
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h15_d11_w0_1_ok (by omega) hwm_0 hd4
                            · 
                              by_cases hwm_1 : w4f < 2
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h15_d11_w1_2_ok (by omega) hwm_1 hd4
                              · 
                                by_cases hwm_2 : w4f < 3
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h15_d11_w2_3_ok (by omega) hwm_2 hd4
                                · 
                                  exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h15_d11_w3_4_ok (by omega) hw4 hd4
                          · 
                            by_cases hdm_4 : dmask < 13
                            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_154_h15_d12_13_ok (by omega) hdm_4 hsub hw4 hd4
                            · 
                              by_cases hdm_5 : dmask < 14
                              · have hdmeq : dmask = 13 := by simp at hhm hdm hw4 hd4; omega
                                subst hdmeq
                                by_cases hwm_0 : w4f < 1
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h15_d13_w0_1_ok (by omega) hwm_0 hd4
                                · 
                                  by_cases hwm_1 : w4f < 2
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h15_d13_w1_2_ok (by omega) hwm_1 hd4
                                  · 
                                    by_cases hwm_2 : w4f < 3
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h15_d13_w2_3_ok (by omega) hwm_2 hd4
                                    · 
                                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h15_d13_w3_4_ok (by omega) hw4 hd4
                              · 
                                by_cases hdm_6 : dmask < 15
                                · have hdmeq : dmask = 14 := by simp at hhm hdm hw4 hd4; omega
                                  subst hdmeq
                                  by_cases hwm_0 : w4f < 1
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h15_d14_w0_1_ok (by omega) hwm_0 hd4
                                  · 
                                    by_cases hwm_1 : w4f < 2
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h15_d14_w1_2_ok (by omega) hwm_1 hd4
                                    · 
                                      by_cases hwm_2 : w4f < 3
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h15_d14_w2_3_ok (by omega) hwm_2 hd4
                                      · 
                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h15_d14_w3_4_ok (by omega) hw4 hd4
                                · 
                                  have hdmeq : dmask = 15 := by simp at hhm hdm hw4 hd4; omega
                                  subst hdmeq
                                  by_cases hwm_0 : w4f < 1
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h15_d15_w0_1_ok (by omega) hwm_0 hd4
                                  · 
                                    by_cases hwm_1 : w4f < 2
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h15_d15_w1_2_ok (by omega) hwm_1 hd4
                                    · 
                                      by_cases hwm_2 : w4f < 3
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h15_d15_w2_3_ok (by omega) hwm_2 hd4
                                      · 
                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_154_h15_d15_w3_4_ok (by omega) hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_155_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_156_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_157_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_158_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 4
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_159_h0_4_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRange partI2_159_h4_7_ok (by omega) hhm_1 hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 8
        · have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
          subst hhmeq
          by_cases hdm_0 : dmask < 7
          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_159_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
          · 
            by_cases hdm_1 : dmask < 8
            · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
              subst hdmeq
              by_cases hwm_0 : w4f < 1
              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_159_h7_d7_w0_1_ok (by omega) hwm_0 hd4
              · 
                by_cases hwm_1 : w4f < 2
                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_159_h7_d7_w1_2_ok (by omega) hwm_1 hd4
                · 
                  by_cases hwm_2 : w4f < 3
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_159_h7_d7_w2_3_ok (by omega) hwm_2 hd4
                  · 
                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_159_h7_d7_w3_4_ok (by omega) hw4 hd4
            · 
              exact comboI2CertOk_of_checkPartI2CertRangeD partI2_159_h7_d8_16_ok (by omega) hdm hsub hw4 hd4
        · 
          by_cases hhm_3 : hmask < 12
          · exact comboI2CertOk_of_checkPartI2CertRange partI2_159_h8_12_ok (by omega) hhm_3 hdm hsub hw4 hd4
          · 
            by_cases hhm_4 : hmask < 14
            · exact comboI2CertOk_of_checkPartI2CertRange partI2_159_h12_14_ok (by omega) hhm_4 hdm hsub hw4 hd4
            · 
              by_cases hhm_5 : hmask < 15
              · exact comboI2CertOk_of_checkPartI2CertRange partI2_159_h14_15_ok (by omega) hhm_5 hdm hsub hw4 hd4
              · 
                have hhmeq : hmask = 15 := by simp at hhm hdm hw4 hd4; omega
                subst hhmeq
                by_cases hdm_0 : dmask < 7
                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_159_h15_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
                · 
                  by_cases hdm_1 : dmask < 8
                  · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
                    subst hdmeq
                    by_cases hwm_0 : w4f < 1
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_159_h15_d7_w0_1_ok (by omega) hwm_0 hd4
                    · 
                      by_cases hwm_1 : w4f < 2
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_159_h15_d7_w1_2_ok (by omega) hwm_1 hd4
                      · 
                        by_cases hwm_2 : w4f < 3
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_159_h15_d7_w2_3_ok (by omega) hwm_2 hd4
                        · 
                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_159_h15_d7_w3_4_ok (by omega) hw4 hd4
                  · 
                    by_cases hdm_2 : dmask < 15
                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_159_h15_d8_15_ok (by omega) hdm_2 hsub hw4 hd4
                    · 
                      have hdmeq : dmask = 15 := by simp at hhm hdm hw4 hd4; omega
                      subst hdmeq
                      by_cases hwm_0 : w4f < 1
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_159_h15_d15_w0_1_ok (by omega) hwm_0 hd4
                      · 
                        by_cases hwm_1 : w4f < 2
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_159_h15_d15_w1_2_ok (by omega) hwm_1 hd4
                        · 
                          by_cases hwm_2 : w4f < 3
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_159_h15_d15_w2_3_ok (by omega) hwm_2 hd4
                          · 
                            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_159_h15_d15_w3_4_ok (by omega) hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_160_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_161_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_162_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 6
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_163_h0_6_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRange partI2_163_h6_7_ok (by omega) hhm_1 hdm hsub hw4 hd4
      · 
        have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
        subst hhmeq
        by_cases hdm_0 : dmask < 7
        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_163_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
        · 
          exact comboI2CertOk_of_checkPartI2CertRangeD partI2_163_h7_d7_8_ok (by omega) hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 4
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_164_h0_4_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRange partI2_164_h4_7_ok (by omega) hhm_1 hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 8
        · have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
          subst hhmeq
          by_cases hdm_0 : dmask < 7
          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_164_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
          · 
            by_cases hdm_1 : dmask < 8
            · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
              subst hdmeq
              by_cases hwm_0 : w4f < 1
              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_164_h7_d7_w0_1_ok (by omega) hwm_0 hd4
              · 
                by_cases hwm_1 : w4f < 2
                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_164_h7_d7_w1_2_ok (by omega) hwm_1 hd4
                · 
                  by_cases hwm_2 : w4f < 3
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_164_h7_d7_w2_3_ok (by omega) hwm_2 hd4
                  · 
                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_164_h7_d7_w3_4_ok (by omega) hw4 hd4
            · 
              exact comboI2CertOk_of_checkPartI2CertRangeD partI2_164_h7_d8_16_ok (by omega) hdm hsub hw4 hd4
        · 
          by_cases hhm_3 : hmask < 12
          · exact comboI2CertOk_of_checkPartI2CertRange partI2_164_h8_12_ok (by omega) hhm_3 hdm hsub hw4 hd4
          · 
            by_cases hhm_4 : hmask < 14
            · exact comboI2CertOk_of_checkPartI2CertRange partI2_164_h12_14_ok (by omega) hhm_4 hdm hsub hw4 hd4
            · 
              by_cases hhm_5 : hmask < 15
              · exact comboI2CertOk_of_checkPartI2CertRange partI2_164_h14_15_ok (by omega) hhm_5 hdm hsub hw4 hd4
              · 
                have hhmeq : hmask = 15 := by simp at hhm hdm hw4 hd4; omega
                subst hhmeq
                by_cases hdm_0 : dmask < 7
                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_164_h15_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
                · 
                  by_cases hdm_1 : dmask < 8
                  · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
                    subst hdmeq
                    by_cases hwm_0 : w4f < 1
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_164_h15_d7_w0_1_ok (by omega) hwm_0 hd4
                    · 
                      by_cases hwm_1 : w4f < 2
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_164_h15_d7_w1_2_ok (by omega) hwm_1 hd4
                      · 
                        by_cases hwm_2 : w4f < 3
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_164_h15_d7_w2_3_ok (by omega) hwm_2 hd4
                        · 
                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_164_h15_d7_w3_4_ok (by omega) hw4 hd4
                  · 
                    by_cases hdm_2 : dmask < 14
                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_164_h15_d8_14_ok (by omega) hdm_2 hsub hw4 hd4
                    · 
                      by_cases hdm_3 : dmask < 15
                      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_164_h15_d14_15_ok (by omega) hdm_3 hsub hw4 hd4
                      · 
                        have hdmeq : dmask = 15 := by simp at hhm hdm hw4 hd4; omega
                        subst hdmeq
                        by_cases hwm_0 : w4f < 1
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_164_h15_d15_w0_1_ok (by omega) hwm_0 hd4
                        · 
                          by_cases hwm_1 : w4f < 2
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_164_h15_d15_w1_2_ok (by omega) hwm_1 hd4
                          · 
                            by_cases hwm_2 : w4f < 3
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_164_h15_d15_w2_3_ok (by omega) hwm_2 hd4
                            · 
                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_164_h15_d15_w3_4_ok (by omega) hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 4
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_165_h0_4_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRange partI2_165_h4_7_ok (by omega) hhm_1 hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 8
        · have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
          subst hhmeq
          by_cases hdm_0 : dmask < 7
          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_165_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
          · 
            by_cases hdm_1 : dmask < 8
            · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
              subst hdmeq
              by_cases hwm_0 : w4f < 1
              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h7_d7_w0_1_ok (by omega) hwm_0 hd4
              · 
                by_cases hwm_1 : w4f < 2
                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h7_d7_w1_2_ok (by omega) hwm_1 hd4
                · 
                  by_cases hwm_2 : w4f < 3
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h7_d7_w2_3_ok (by omega) hwm_2 hd4
                  · 
                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h7_d7_w3_4_ok (by omega) hw4 hd4
            · 
              exact comboI2CertOk_of_checkPartI2CertRangeD partI2_165_h7_d8_16_ok (by omega) hdm hsub hw4 hd4
        · 
          by_cases hhm_3 : hmask < 11
          · exact comboI2CertOk_of_checkPartI2CertRange partI2_165_h8_11_ok (by omega) hhm_3 hdm hsub hw4 hd4
          · 
            by_cases hhm_4 : hmask < 12
            · have hhmeq : hmask = 11 := by simp at hhm hdm hw4 hd4; omega
              subst hhmeq
              by_cases hdm_0 : dmask < 11
              · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_165_h11_d0_11_ok (by omega) hdm_0 hsub hw4 hd4
              · 
                by_cases hdm_1 : dmask < 12
                · have hdmeq : dmask = 11 := by simp at hhm hdm hw4 hd4; omega
                  subst hdmeq
                  by_cases hwm_0 : w4f < 1
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h11_d11_w0_1_ok (by omega) hwm_0 hd4
                  · 
                    by_cases hwm_1 : w4f < 2
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h11_d11_w1_2_ok (by omega) hwm_1 hd4
                    · 
                      by_cases hwm_2 : w4f < 3
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h11_d11_w2_3_ok (by omega) hwm_2 hd4
                      · 
                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h11_d11_w3_4_ok (by omega) hw4 hd4
                · 
                  exact comboI2CertOk_of_checkPartI2CertRangeD partI2_165_h11_d12_16_ok (by omega) hdm hsub hw4 hd4
            · 
              by_cases hhm_5 : hmask < 13
              · have hhmeq : hmask = 12 := by simp at hhm hdm hw4 hd4; omega
                subst hhmeq
                by_cases hdm_0 : dmask < 12
                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_165_h12_d0_12_ok (by omega) hdm_0 hsub hw4 hd4
                · 
                  by_cases hdm_1 : dmask < 13
                  · have hdmeq : dmask = 12 := by simp at hhm hdm hw4 hd4; omega
                    subst hdmeq
                    by_cases hwm_0 : w4f < 1
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h12_d12_w0_1_ok (by omega) hwm_0 hd4
                    · 
                      by_cases hwm_1 : w4f < 2
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h12_d12_w1_2_ok (by omega) hwm_1 hd4
                      · 
                        by_cases hwm_2 : w4f < 3
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h12_d12_w2_3_ok (by omega) hwm_2 hd4
                        · 
                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h12_d12_w3_4_ok (by omega) hw4 hd4
                  · 
                    exact comboI2CertOk_of_checkPartI2CertRangeD partI2_165_h12_d13_16_ok (by omega) hdm hsub hw4 hd4
              · 
                by_cases hhm_6 : hmask < 14
                · have hhmeq : hmask = 13 := by simp at hhm hdm hw4 hd4; omega
                  subst hhmeq
                  by_cases hdm_0 : dmask < 5
                  · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_165_h13_d0_5_ok (by omega) hdm_0 hsub hw4 hd4
                  · 
                    by_cases hdm_1 : dmask < 8
                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_165_h13_d5_8_ok (by omega) hdm_1 hsub hw4 hd4
                    · 
                      by_cases hdm_2 : dmask < 12
                      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_165_h13_d8_12_ok (by omega) hdm_2 hsub hw4 hd4
                      · 
                        by_cases hdm_3 : dmask < 13
                        · have hdmeq : dmask = 12 := by simp at hhm hdm hw4 hd4; omega
                          subst hdmeq
                          by_cases hwm_0 : w4f < 1
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h13_d12_w0_1_ok (by omega) hwm_0 hd4
                          · 
                            by_cases hwm_1 : w4f < 2
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h13_d12_w1_2_ok (by omega) hwm_1 hd4
                            · 
                              by_cases hwm_2 : w4f < 3
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h13_d12_w2_3_ok (by omega) hwm_2 hd4
                              · 
                                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h13_d12_w3_4_ok (by omega) hw4 hd4
                        · 
                          by_cases hdm_4 : dmask < 14
                          · have hdmeq : dmask = 13 := by simp at hhm hdm hw4 hd4; omega
                            subst hdmeq
                            by_cases hwm_0 : w4f < 1
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h13_d13_w0_1_ok (by omega) hwm_0 hd4
                            · 
                              by_cases hwm_1 : w4f < 2
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h13_d13_w1_2_ok (by omega) hwm_1 hd4
                              · 
                                by_cases hwm_2 : w4f < 3
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h13_d13_w2_3_ok (by omega) hwm_2 hd4
                                · 
                                  exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h13_d13_w3_4_ok (by omega) hw4 hd4
                          · 
                            exact comboI2CertOk_of_checkPartI2CertRangeD partI2_165_h13_d14_16_ok (by omega) hdm hsub hw4 hd4
                · 
                  by_cases hhm_7 : hmask < 15
                  · have hhmeq : hmask = 14 := by simp at hhm hdm hw4 hd4; omega
                    subst hhmeq
                    by_cases hdm_0 : dmask < 12
                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_165_h14_d0_12_ok (by omega) hdm_0 hsub hw4 hd4
                    · 
                      by_cases hdm_1 : dmask < 13
                      · have hdmeq : dmask = 12 := by simp at hhm hdm hw4 hd4; omega
                        subst hdmeq
                        by_cases hwm_0 : w4f < 1
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h14_d12_w0_1_ok (by omega) hwm_0 hd4
                        · 
                          by_cases hwm_1 : w4f < 2
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h14_d12_w1_2_ok (by omega) hwm_1 hd4
                          · 
                            by_cases hwm_2 : w4f < 3
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h14_d12_w2_3_ok (by omega) hwm_2 hd4
                            · 
                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h14_d12_w3_4_ok (by omega) hw4 hd4
                      · 
                        by_cases hdm_2 : dmask < 14
                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_165_h14_d13_14_ok (by omega) hdm_2 hsub hw4 hd4
                        · 
                          by_cases hdm_3 : dmask < 15
                          · have hdmeq : dmask = 14 := by simp at hhm hdm hw4 hd4; omega
                            subst hdmeq
                            by_cases hwm_0 : w4f < 1
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h14_d14_w0_1_ok (by omega) hwm_0 hd4
                            · 
                              by_cases hwm_1 : w4f < 2
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h14_d14_w1_2_ok (by omega) hwm_1 hd4
                              · 
                                by_cases hwm_2 : w4f < 3
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h14_d14_w2_3_ok (by omega) hwm_2 hd4
                                · 
                                  exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h14_d14_w3_4_ok (by omega) hw4 hd4
                          · 
                            exact comboI2CertOk_of_checkPartI2CertRangeD partI2_165_h14_d15_16_ok (by omega) hdm hsub hw4 hd4
                  · 
                    have hhmeq : hmask = 15 := by simp at hhm hdm hw4 hd4; omega
                    subst hhmeq
                    by_cases hdm_0 : dmask < 7
                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_165_h15_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
                    · 
                      by_cases hdm_1 : dmask < 8
                      · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
                        subst hdmeq
                        by_cases hwm_0 : w4f < 1
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h15_d7_w0_1_ok (by omega) hwm_0 hd4
                        · 
                          by_cases hwm_1 : w4f < 2
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h15_d7_w1_2_ok (by omega) hwm_1 hd4
                          · 
                            by_cases hwm_2 : w4f < 3
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h15_d7_w2_3_ok (by omega) hwm_2 hd4
                            · 
                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h15_d7_w3_4_ok (by omega) hw4 hd4
                      · 
                        by_cases hdm_2 : dmask < 11
                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_165_h15_d8_11_ok (by omega) hdm_2 hsub hw4 hd4
                        · 
                          by_cases hdm_3 : dmask < 12
                          · have hdmeq : dmask = 11 := by simp at hhm hdm hw4 hd4; omega
                            subst hdmeq
                            by_cases hwm_0 : w4f < 1
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h15_d11_w0_1_ok (by omega) hwm_0 hd4
                            · 
                              by_cases hwm_1 : w4f < 2
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h15_d11_w1_2_ok (by omega) hwm_1 hd4
                              · 
                                by_cases hwm_2 : w4f < 3
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h15_d11_w2_3_ok (by omega) hwm_2 hd4
                                · 
                                  exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h15_d11_w3_4_ok (by omega) hw4 hd4
                          · 
                            by_cases hdm_4 : dmask < 13
                            · have hdmeq : dmask = 12 := by simp at hhm hdm hw4 hd4; omega
                              subst hdmeq
                              by_cases hwm_0 : w4f < 1
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h15_d12_w0_1_ok (by omega) hwm_0 hd4
                              · 
                                by_cases hwm_1 : w4f < 2
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h15_d12_w1_2_ok (by omega) hwm_1 hd4
                                · 
                                  by_cases hwm_2 : w4f < 3
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h15_d12_w2_3_ok (by omega) hwm_2 hd4
                                  · 
                                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h15_d12_w3_4_ok (by omega) hw4 hd4
                            · 
                              by_cases hdm_5 : dmask < 14
                              · have hdmeq : dmask = 13 := by simp at hhm hdm hw4 hd4; omega
                                subst hdmeq
                                by_cases hwm_0 : w4f < 1
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h15_d13_w0_1_ok (by omega) hwm_0 hd4
                                · 
                                  by_cases hwm_1 : w4f < 2
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h15_d13_w1_2_ok (by omega) hwm_1 hd4
                                  · 
                                    by_cases hwm_2 : w4f < 3
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h15_d13_w2_3_ok (by omega) hwm_2 hd4
                                    · 
                                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h15_d13_w3_4_ok (by omega) hw4 hd4
                              · 
                                by_cases hdm_6 : dmask < 15
                                · have hdmeq : dmask = 14 := by simp at hhm hdm hw4 hd4; omega
                                  subst hdmeq
                                  by_cases hwm_0 : w4f < 1
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h15_d14_w0_1_ok (by omega) hwm_0 hd4
                                  · 
                                    by_cases hwm_1 : w4f < 2
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h15_d14_w1_2_ok (by omega) hwm_1 hd4
                                    · 
                                      by_cases hwm_2 : w4f < 3
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h15_d14_w2_3_ok (by omega) hwm_2 hd4
                                      · 
                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h15_d14_w3_4_ok (by omega) hw4 hd4
                                · 
                                  have hdmeq : dmask = 15 := by simp at hhm hdm hw4 hd4; omega
                                  subst hdmeq
                                  by_cases hwm_0 : w4f < 1
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h15_d15_w0_1_ok (by omega) hwm_0 hd4
                                  · 
                                    by_cases hwm_1 : w4f < 2
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h15_d15_w1_2_ok (by omega) hwm_1 hd4
                                    · 
                                      by_cases hwm_2 : w4f < 3
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h15_d15_w2_3_ok (by omega) hwm_2 hd4
                                      · 
                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_165_h15_d15_w3_4_ok (by omega) hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 4
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_166_h0_4_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRange partI2_166_h4_7_ok (by omega) hhm_1 hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 8
        · have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
          subst hhmeq
          by_cases hdm_0 : dmask < 7
          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_166_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
          · 
            by_cases hdm_1 : dmask < 8
            · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
              subst hdmeq
              by_cases hwm_0 : w4f < 1
              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h7_d7_w0_1_ok (by omega) hwm_0 hd4
              · 
                by_cases hwm_1 : w4f < 2
                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h7_d7_w1_2_ok (by omega) hwm_1 hd4
                · 
                  by_cases hwm_2 : w4f < 3
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h7_d7_w2_3_ok (by omega) hwm_2 hd4
                  · 
                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h7_d7_w3_4_ok (by omega) hw4 hd4
            · 
              exact comboI2CertOk_of_checkPartI2CertRangeD partI2_166_h7_d8_16_ok (by omega) hdm hsub hw4 hd4
        · 
          by_cases hhm_3 : hmask < 11
          · exact comboI2CertOk_of_checkPartI2CertRange partI2_166_h8_11_ok (by omega) hhm_3 hdm hsub hw4 hd4
          · 
            by_cases hhm_4 : hmask < 12
            · have hhmeq : hmask = 11 := by simp at hhm hdm hw4 hd4; omega
              subst hhmeq
              by_cases hdm_0 : dmask < 11
              · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_166_h11_d0_11_ok (by omega) hdm_0 hsub hw4 hd4
              · 
                by_cases hdm_1 : dmask < 12
                · have hdmeq : dmask = 11 := by simp at hhm hdm hw4 hd4; omega
                  subst hdmeq
                  by_cases hwm_0 : w4f < 1
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h11_d11_w0_1_ok (by omega) hwm_0 hd4
                  · 
                    by_cases hwm_1 : w4f < 2
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h11_d11_w1_2_ok (by omega) hwm_1 hd4
                    · 
                      by_cases hwm_2 : w4f < 3
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h11_d11_w2_3_ok (by omega) hwm_2 hd4
                      · 
                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h11_d11_w3_4_ok (by omega) hw4 hd4
                · 
                  exact comboI2CertOk_of_checkPartI2CertRangeD partI2_166_h11_d12_16_ok (by omega) hdm hsub hw4 hd4
            · 
              by_cases hhm_5 : hmask < 13
              · exact comboI2CertOk_of_checkPartI2CertRange partI2_166_h12_13_ok (by omega) hhm_5 hdm hsub hw4 hd4
              · 
                by_cases hhm_6 : hmask < 14
                · have hhmeq : hmask = 13 := by simp at hhm hdm hw4 hd4; omega
                  subst hhmeq
                  by_cases hdm_0 : dmask < 13
                  · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_166_h13_d0_13_ok (by omega) hdm_0 hsub hw4 hd4
                  · 
                    by_cases hdm_1 : dmask < 14
                    · have hdmeq : dmask = 13 := by simp at hhm hdm hw4 hd4; omega
                      subst hdmeq
                      by_cases hwm_0 : w4f < 1
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h13_d13_w0_1_ok (by omega) hwm_0 hd4
                      · 
                        by_cases hwm_1 : w4f < 2
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h13_d13_w1_2_ok (by omega) hwm_1 hd4
                        · 
                          by_cases hwm_2 : w4f < 3
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h13_d13_w2_3_ok (by omega) hwm_2 hd4
                          · 
                            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h13_d13_w3_4_ok (by omega) hw4 hd4
                    · 
                      exact comboI2CertOk_of_checkPartI2CertRangeD partI2_166_h13_d14_16_ok (by omega) hdm hsub hw4 hd4
                · 
                  by_cases hhm_7 : hmask < 15
                  · have hhmeq : hmask = 14 := by simp at hhm hdm hw4 hd4; omega
                    subst hhmeq
                    by_cases hdm_0 : dmask < 14
                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_166_h14_d0_14_ok (by omega) hdm_0 hsub hw4 hd4
                    · 
                      by_cases hdm_1 : dmask < 15
                      · have hdmeq : dmask = 14 := by simp at hhm hdm hw4 hd4; omega
                        subst hdmeq
                        by_cases hwm_0 : w4f < 1
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h14_d14_w0_1_ok (by omega) hwm_0 hd4
                        · 
                          by_cases hwm_1 : w4f < 2
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h14_d14_w1_2_ok (by omega) hwm_1 hd4
                          · 
                            by_cases hwm_2 : w4f < 3
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h14_d14_w2_3_ok (by omega) hwm_2 hd4
                            · 
                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h14_d14_w3_4_ok (by omega) hw4 hd4
                      · 
                        exact comboI2CertOk_of_checkPartI2CertRangeD partI2_166_h14_d15_16_ok (by omega) hdm hsub hw4 hd4
                  · 
                    have hhmeq : hmask = 15 := by simp at hhm hdm hw4 hd4; omega
                    subst hhmeq
                    by_cases hdm_0 : dmask < 7
                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_166_h15_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
                    · 
                      by_cases hdm_1 : dmask < 8
                      · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
                        subst hdmeq
                        by_cases hwm_0 : w4f < 1
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h15_d7_w0_1_ok (by omega) hwm_0 hd4
                        · 
                          by_cases hwm_1 : w4f < 2
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h15_d7_w1_2_ok (by omega) hwm_1 hd4
                          · 
                            by_cases hwm_2 : w4f < 3
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h15_d7_w2_3_ok (by omega) hwm_2 hd4
                            · 
                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h15_d7_w3_4_ok (by omega) hw4 hd4
                      · 
                        by_cases hdm_2 : dmask < 11
                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_166_h15_d8_11_ok (by omega) hdm_2 hsub hw4 hd4
                        · 
                          by_cases hdm_3 : dmask < 12
                          · have hdmeq : dmask = 11 := by simp at hhm hdm hw4 hd4; omega
                            subst hdmeq
                            by_cases hwm_0 : w4f < 1
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h15_d11_w0_1_ok (by omega) hwm_0 hd4
                            · 
                              by_cases hwm_1 : w4f < 2
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h15_d11_w1_2_ok (by omega) hwm_1 hd4
                              · 
                                by_cases hwm_2 : w4f < 3
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h15_d11_w2_3_ok (by omega) hwm_2 hd4
                                · 
                                  exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h15_d11_w3_4_ok (by omega) hw4 hd4
                          · 
                            by_cases hdm_4 : dmask < 13
                            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_166_h15_d12_13_ok (by omega) hdm_4 hsub hw4 hd4
                            · 
                              by_cases hdm_5 : dmask < 14
                              · have hdmeq : dmask = 13 := by simp at hhm hdm hw4 hd4; omega
                                subst hdmeq
                                by_cases hwm_0 : w4f < 1
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h15_d13_w0_1_ok (by omega) hwm_0 hd4
                                · 
                                  by_cases hwm_1 : w4f < 2
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h15_d13_w1_2_ok (by omega) hwm_1 hd4
                                  · 
                                    by_cases hwm_2 : w4f < 3
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h15_d13_w2_3_ok (by omega) hwm_2 hd4
                                    · 
                                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h15_d13_w3_4_ok (by omega) hw4 hd4
                              · 
                                by_cases hdm_6 : dmask < 15
                                · have hdmeq : dmask = 14 := by simp at hhm hdm hw4 hd4; omega
                                  subst hdmeq
                                  by_cases hwm_0 : w4f < 1
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h15_d14_w0_1_ok (by omega) hwm_0 hd4
                                  · 
                                    by_cases hwm_1 : w4f < 2
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h15_d14_w1_2_ok (by omega) hwm_1 hd4
                                    · 
                                      by_cases hwm_2 : w4f < 3
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h15_d14_w2_3_ok (by omega) hwm_2 hd4
                                      · 
                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h15_d14_w3_4_ok (by omega) hw4 hd4
                                · 
                                  have hdmeq : dmask = 15 := by simp at hhm hdm hw4 hd4; omega
                                  subst hdmeq
                                  by_cases hwm_0 : w4f < 1
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h15_d15_w0_1_ok (by omega) hwm_0 hd4
                                  · 
                                    by_cases hwm_1 : w4f < 2
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h15_d15_w1_2_ok (by omega) hwm_1 hd4
                                    · 
                                      by_cases hwm_2 : w4f < 3
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h15_d15_w2_3_ok (by omega) hwm_2 hd4
                                      · 
                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_166_h15_d15_w3_4_ok (by omega) hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 4
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_167_h0_4_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 8
      · exact comboI2CertOk_of_checkPartI2CertRange partI2_167_h4_8_ok (by omega) hhm_1 hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 12
        · exact comboI2CertOk_of_checkPartI2CertRange partI2_167_h8_12_ok (by omega) hhm_2 hdm hsub hw4 hd4
        · 
          by_cases hhm_3 : hmask < 13
          · exact comboI2CertOk_of_checkPartI2CertRange partI2_167_h12_13_ok (by omega) hhm_3 hdm hsub hw4 hd4
          · 
            by_cases hhm_4 : hmask < 14
            · have hhmeq : hmask = 13 := by simp at hhm hdm hw4 hd4; omega
              subst hhmeq
              by_cases hdm_0 : dmask < 13
              · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_167_h13_d0_13_ok (by omega) hdm_0 hsub hw4 hd4
              · 
                by_cases hdm_1 : dmask < 14
                · have hdmeq : dmask = 13 := by simp at hhm hdm hw4 hd4; omega
                  subst hdmeq
                  by_cases hwm_0 : w4f < 1
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_167_h13_d13_w0_1_ok (by omega) hwm_0 hd4
                  · 
                    by_cases hwm_1 : w4f < 2
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_167_h13_d13_w1_2_ok (by omega) hwm_1 hd4
                    · 
                      by_cases hwm_2 : w4f < 3
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_167_h13_d13_w2_3_ok (by omega) hwm_2 hd4
                      · 
                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_167_h13_d13_w3_4_ok (by omega) hw4 hd4
                · 
                  exact comboI2CertOk_of_checkPartI2CertRangeD partI2_167_h13_d14_16_ok (by omega) hdm hsub hw4 hd4
            · 
              by_cases hhm_5 : hmask < 15
              · exact comboI2CertOk_of_checkPartI2CertRange partI2_167_h14_15_ok (by omega) hhm_5 hdm hsub hw4 hd4
              · 
                have hhmeq : hmask = 15 := by simp at hhm hdm hw4 hd4; omega
                subst hhmeq
                by_cases hdm_0 : dmask < 13
                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_167_h15_d0_13_ok (by omega) hdm_0 hsub hw4 hd4
                · 
                  by_cases hdm_1 : dmask < 14
                  · have hdmeq : dmask = 13 := by simp at hhm hdm hw4 hd4; omega
                    subst hdmeq
                    by_cases hwm_0 : w4f < 1
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_167_h15_d13_w0_1_ok (by omega) hwm_0 hd4
                    · 
                      by_cases hwm_1 : w4f < 2
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_167_h15_d13_w1_2_ok (by omega) hwm_1 hd4
                      · 
                        by_cases hwm_2 : w4f < 3
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_167_h15_d13_w2_3_ok (by omega) hwm_2 hd4
                        · 
                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_167_h15_d13_w3_4_ok (by omega) hw4 hd4
                  · 
                    by_cases hdm_2 : dmask < 15
                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_167_h15_d14_15_ok (by omega) hdm_2 hsub hw4 hd4
                    · 
                      have hdmeq : dmask = 15 := by simp at hhm hdm hw4 hd4; omega
                      subst hdmeq
                      by_cases hwm_0 : w4f < 1
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_167_h15_d15_w0_1_ok (by omega) hwm_0 hd4
                      · 
                        by_cases hwm_1 : w4f < 2
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_167_h15_d15_w1_2_ok (by omega) hwm_1 hd4
                        · 
                          by_cases hwm_2 : w4f < 3
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_167_h15_d15_w2_3_ok (by omega) hwm_2 hd4
                          · 
                            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_167_h15_d15_w3_4_ok (by omega) hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 4
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_168_h0_4_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 8
      · exact comboI2CertOk_of_checkPartI2CertRange partI2_168_h4_8_ok (by omega) hhm_1 hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 11
        · exact comboI2CertOk_of_checkPartI2CertRange partI2_168_h8_11_ok (by omega) hhm_2 hdm hsub hw4 hd4
        · 
          by_cases hhm_3 : hmask < 12
          · have hhmeq : hmask = 11 := by simp at hhm hdm hw4 hd4; omega
            subst hhmeq
            by_cases hdm_0 : dmask < 11
            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_168_h11_d0_11_ok (by omega) hdm_0 hsub hw4 hd4
            · 
              by_cases hdm_1 : dmask < 12
              · have hdmeq : dmask = 11 := by simp at hhm hdm hw4 hd4; omega
                subst hdmeq
                by_cases hwm_0 : w4f < 1
                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_168_h11_d11_w0_1_ok (by omega) hwm_0 hd4
                · 
                  by_cases hwm_1 : w4f < 2
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_168_h11_d11_w1_2_ok (by omega) hwm_1 hd4
                  · 
                    by_cases hwm_2 : w4f < 3
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_168_h11_d11_w2_3_ok (by omega) hwm_2 hd4
                    · 
                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_168_h11_d11_w3_4_ok (by omega) hw4 hd4
              · 
                exact comboI2CertOk_of_checkPartI2CertRangeD partI2_168_h11_d12_16_ok (by omega) hdm hsub hw4 hd4
          · 
            by_cases hhm_4 : hmask < 14
            · exact comboI2CertOk_of_checkPartI2CertRange partI2_168_h12_14_ok (by omega) hhm_4 hdm hsub hw4 hd4
            · 
              by_cases hhm_5 : hmask < 15
              · have hhmeq : hmask = 14 := by simp at hhm hdm hw4 hd4; omega
                subst hhmeq
                by_cases hdm_0 : dmask < 14
                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_168_h14_d0_14_ok (by omega) hdm_0 hsub hw4 hd4
                · 
                  exact comboI2CertOk_of_checkPartI2CertRangeD partI2_168_h14_d14_16_ok (by omega) hdm hsub hw4 hd4
              · 
                have hhmeq : hmask = 15 := by simp at hhm hdm hw4 hd4; omega
                subst hhmeq
                by_cases hdm_0 : dmask < 11
                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_168_h15_d0_11_ok (by omega) hdm_0 hsub hw4 hd4
                · 
                  by_cases hdm_1 : dmask < 12
                  · have hdmeq : dmask = 11 := by simp at hhm hdm hw4 hd4; omega
                    subst hdmeq
                    by_cases hwm_0 : w4f < 1
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_168_h15_d11_w0_1_ok (by omega) hwm_0 hd4
                    · 
                      by_cases hwm_1 : w4f < 2
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_168_h15_d11_w1_2_ok (by omega) hwm_1 hd4
                      · 
                        by_cases hwm_2 : w4f < 3
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_168_h15_d11_w2_3_ok (by omega) hwm_2 hd4
                        · 
                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_168_h15_d11_w3_4_ok (by omega) hw4 hd4
                  · 
                    by_cases hdm_2 : dmask < 14
                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_168_h15_d12_14_ok (by omega) hdm_2 hsub hw4 hd4
                    · 
                      by_cases hdm_3 : dmask < 15
                      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_168_h15_d14_15_ok (by omega) hdm_3 hsub hw4 hd4
                      · 
                        have hdmeq : dmask = 15 := by simp at hhm hdm hw4 hd4; omega
                        subst hdmeq
                        by_cases hwm_0 : w4f < 1
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_168_h15_d15_w0_1_ok (by omega) hwm_0 hd4
                        · 
                          by_cases hwm_1 : w4f < 2
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_168_h15_d15_w1_2_ok (by omega) hwm_1 hd4
                          · 
                            by_cases hwm_2 : w4f < 3
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_168_h15_d15_w2_3_ok (by omega) hwm_2 hd4
                            · 
                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_168_h15_d15_w3_4_ok (by omega) hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 4
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_169_h0_4_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRange partI2_169_h4_7_ok (by omega) hhm_1 hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 8
        · have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
          subst hhmeq
          by_cases hdm_0 : dmask < 7
          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_169_h7_d0_7_ok (by omega) hdm_0 hsub hw4 hd4
          · 
            by_cases hdm_1 : dmask < 8
            · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
              subst hdmeq
              by_cases hwm_0 : w4f < 1
              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h7_d7_w0_1_ok (by omega) hwm_0 hd4
              · 
                by_cases hwm_1 : w4f < 2
                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h7_d7_w1_2_ok (by omega) hwm_1 hd4
                · 
                  by_cases hwm_2 : w4f < 3
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h7_d7_w2_3_ok (by omega) hwm_2 hd4
                  · 
                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h7_d7_w3_4_ok (by omega) hw4 hd4
            · 
              exact comboI2CertOk_of_checkPartI2CertRangeD partI2_169_h7_d8_16_ok (by omega) hdm hsub hw4 hd4
        · 
          by_cases hhm_3 : hmask < 10
          · exact comboI2CertOk_of_checkPartI2CertRange partI2_169_h8_10_ok (by omega) hhm_3 hdm hsub hw4 hd4
          · 
            by_cases hhm_4 : hmask < 11
            · exact comboI2CertOk_of_checkPartI2CertRange partI2_169_h10_11_ok (by omega) hhm_4 hdm hsub hw4 hd4
            · 
              by_cases hhm_5 : hmask < 12
              · have hhmeq : hmask = 11 := by simp at hhm hdm hw4 hd4; omega
                subst hhmeq
                by_cases hdm_0 : dmask < 10
                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_169_h11_d0_10_ok (by omega) hdm_0 hsub hw4 hd4
                · 
                  by_cases hdm_1 : dmask < 11
                  · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_169_h11_d10_11_ok (by omega) hdm_1 hsub hw4 hd4
                  · 
                    exact comboI2CertOk_of_checkPartI2CertRangeD partI2_169_h11_d11_16_ok (by omega) hdm hsub hw4 hd4
              · 
                by_cases hhm_6 : hmask < 13
                · exact comboI2CertOk_of_checkPartI2CertRange partI2_169_h12_13_ok (by omega) hhm_6 hdm hsub hw4 hd4
                · 
                  by_cases hhm_7 : hmask < 14
                  · have hhmeq : hmask = 13 := by simp at hhm hdm hw4 hd4; omega
                    subst hhmeq
                    by_cases hdm_0 : dmask < 5
                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_169_h13_d0_5_ok (by omega) hdm_0 hsub hw4 hd4
                    · 
                      by_cases hdm_1 : dmask < 6
                      · have hdmeq : dmask = 5 := by simp at hhm hdm hw4 hd4; omega
                        subst hdmeq
                        by_cases hwm_0 : w4f < 1
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h13_d5_w0_1_ok (by omega) hwm_0 hd4
                        · 
                          by_cases hwm_1 : w4f < 2
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h13_d5_w1_2_ok (by omega) hwm_1 hd4
                          · 
                            by_cases hwm_2 : w4f < 3
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h13_d5_w2_3_ok (by omega) hwm_2 hd4
                            · 
                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h13_d5_w3_4_ok (by omega) hw4 hd4
                      · 
                        by_cases hdm_2 : dmask < 12
                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_169_h13_d6_12_ok (by omega) hdm_2 hsub hw4 hd4
                        · 
                          by_cases hdm_3 : dmask < 13
                          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_169_h13_d12_13_ok (by omega) hdm_3 hsub hw4 hd4
                          · 
                            by_cases hdm_4 : dmask < 14
                            · have hdmeq : dmask = 13 := by simp at hhm hdm hw4 hd4; omega
                              subst hdmeq
                              by_cases hwm_0 : w4f < 1
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h13_d13_w0_1_ok (by omega) hwm_0 hd4
                              · 
                                by_cases hwm_1 : w4f < 2
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h13_d13_w1_2_ok (by omega) hwm_1 hd4
                                · 
                                  by_cases hwm_2 : w4f < 3
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h13_d13_w2_3_ok (by omega) hwm_2 hd4
                                  · 
                                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h13_d13_w3_4_ok (by omega) hw4 hd4
                            · 
                              exact comboI2CertOk_of_checkPartI2CertRangeD partI2_169_h13_d14_16_ok (by omega) hdm hsub hw4 hd4
                  · 
                    by_cases hhm_8 : hmask < 15
                    · have hhmeq : hmask = 14 := by simp at hhm hdm hw4 hd4; omega
                      subst hhmeq
                      by_cases hdm_0 : dmask < 6
                      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_169_h14_d0_6_ok (by omega) hdm_0 hsub hw4 hd4
                      · 
                        by_cases hdm_1 : dmask < 10
                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_169_h14_d6_10_ok (by omega) hdm_1 hsub hw4 hd4
                        · 
                          by_cases hdm_2 : dmask < 14
                          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_169_h14_d10_14_ok (by omega) hdm_2 hsub hw4 hd4
                          · 
                            by_cases hdm_3 : dmask < 15
                            · have hdmeq : dmask = 14 := by simp at hhm hdm hw4 hd4; omega
                              subst hdmeq
                              by_cases hwm_0 : w4f < 1
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h14_d14_w0_1_ok (by omega) hwm_0 hd4
                              · 
                                by_cases hwm_1 : w4f < 2
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h14_d14_w1_2_ok (by omega) hwm_1 hd4
                                · 
                                  by_cases hwm_2 : w4f < 3
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h14_d14_w2_3_ok (by omega) hwm_2 hd4
                                  · 
                                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h14_d14_w3_4_ok (by omega) hw4 hd4
                            · 
                              exact comboI2CertOk_of_checkPartI2CertRangeD partI2_169_h14_d15_16_ok (by omega) hdm hsub hw4 hd4
                    · 
                      have hhmeq : hmask = 15 := by simp at hhm hdm hw4 hd4; omega
                      subst hhmeq
                      by_cases hdm_0 : dmask < 1
                      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_169_h15_d0_1_ok (by omega) hdm_0 hsub hw4 hd4
                      · 
                        by_cases hdm_1 : dmask < 2
                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_169_h15_d1_2_ok (by omega) hdm_1 hsub hw4 hd4
                        · 
                          by_cases hdm_2 : dmask < 3
                          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_169_h15_d2_3_ok (by omega) hdm_2 hsub hw4 hd4
                          · 
                            by_cases hdm_3 : dmask < 4
                            · have hdmeq : dmask = 3 := by simp at hhm hdm hw4 hd4; omega
                              subst hdmeq
                              by_cases hwm_0 : w4f < 1
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d3_w0_1_ok (by omega) hwm_0 hd4
                              · 
                                by_cases hwm_1 : w4f < 2
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d3_w1_2_ok (by omega) hwm_1 hd4
                                · 
                                  by_cases hwm_2 : w4f < 3
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d3_w2_3_ok (by omega) hwm_2 hd4
                                  · 
                                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d3_w3_4_ok (by omega) hw4 hd4
                            · 
                              by_cases hdm_4 : dmask < 5
                              · have hdmeq : dmask = 4 := by simp at hhm hdm hw4 hd4; omega
                                subst hdmeq
                                by_cases hwm_0 : w4f < 1
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d4_w0_1_ok (by omega) hwm_0 hd4
                                · 
                                  by_cases hwm_1 : w4f < 2
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d4_w1_2_ok (by omega) hwm_1 hd4
                                  · 
                                    by_cases hwm_2 : w4f < 3
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d4_w2_3_ok (by omega) hwm_2 hd4
                                    · 
                                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d4_w3_4_ok (by omega) hw4 hd4
                              · 
                                by_cases hdm_5 : dmask < 6
                                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_169_h15_d5_6_ok (by omega) hdm_5 hsub hw4 hd4
                                · 
                                  by_cases hdm_6 : dmask < 7
                                  · have hdmeq : dmask = 6 := by simp at hhm hdm hw4 hd4; omega
                                    subst hdmeq
                                    by_cases hwm_0 : w4f < 1
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d6_w0_1_ok (by omega) hwm_0 hd4
                                    · 
                                      by_cases hwm_1 : w4f < 2
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d6_w1_2_ok (by omega) hwm_1 hd4
                                      · 
                                        by_cases hwm_2 : w4f < 3
                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d6_w2_3_ok (by omega) hwm_2 hd4
                                        · 
                                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d6_w3_4_ok (by omega) hw4 hd4
                                  · 
                                    by_cases hdm_7 : dmask < 8
                                    · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
                                      subst hdmeq
                                      by_cases hwm_0 : w4f < 1
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d7_w0_1_ok (by omega) hwm_0 hd4
                                      · 
                                        by_cases hwm_1 : w4f < 2
                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d7_w1_2_ok (by omega) hwm_1 hd4
                                        · 
                                          by_cases hwm_2 : w4f < 3
                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d7_w2_3_ok (by omega) hwm_2 hd4
                                          · 
                                            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d7_w3_4_ok (by omega) hw4 hd4
                                    · 
                                      by_cases hdm_8 : dmask < 10
                                      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_169_h15_d8_10_ok (by omega) hdm_8 hsub hw4 hd4
                                      · 
                                        by_cases hdm_9 : dmask < 11
                                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_169_h15_d10_11_ok (by omega) hdm_9 hsub hw4 hd4
                                        · 
                                          by_cases hdm_10 : dmask < 12
                                          · have hdmeq : dmask = 11 := by simp at hhm hdm hw4 hd4; omega
                                            subst hdmeq
                                            by_cases hwm_0 : w4f < 1
                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d11_w0_1_ok (by omega) hwm_0 hd4
                                            · 
                                              by_cases hwm_1 : w4f < 2
                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d11_w1_2_ok (by omega) hwm_1 hd4
                                              · 
                                                by_cases hwm_2 : w4f < 3
                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d11_w2_3_ok (by omega) hwm_2 hd4
                                                · 
                                                  exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d11_w3_4_ok (by omega) hw4 hd4
                                          · 
                                            by_cases hdm_11 : dmask < 13
                                            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_169_h15_d12_13_ok (by omega) hdm_11 hsub hw4 hd4
                                            · 
                                              by_cases hdm_12 : dmask < 14
                                              · have hdmeq : dmask = 13 := by simp at hhm hdm hw4 hd4; omega
                                                subst hdmeq
                                                by_cases hwm_0 : w4f < 1
                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d13_w0_1_ok (by omega) hwm_0 hd4
                                                · 
                                                  by_cases hwm_1 : w4f < 2
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d13_w1_2_ok (by omega) hwm_1 hd4
                                                  · 
                                                    by_cases hwm_2 : w4f < 3
                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d13_w2_3_ok (by omega) hwm_2 hd4
                                                    · 
                                                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d13_w3_4_ok (by omega) hw4 hd4
                                              · 
                                                by_cases hdm_13 : dmask < 15
                                                · have hdmeq : dmask = 14 := by simp at hhm hdm hw4 hd4; omega
                                                  subst hdmeq
                                                  by_cases hwm_0 : w4f < 1
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d14_w0_1_ok (by omega) hwm_0 hd4
                                                  · 
                                                    by_cases hwm_1 : w4f < 2
                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d14_w1_2_ok (by omega) hwm_1 hd4
                                                    · 
                                                      by_cases hwm_2 : w4f < 3
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d14_w2_3_ok (by omega) hwm_2 hd4
                                                      · 
                                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d14_w3_4_ok (by omega) hw4 hd4
                                                · 
                                                  have hdmeq : dmask = 15 := by simp at hhm hdm hw4 hd4; omega
                                                  subst hdmeq
                                                  by_cases hwm_0 : w4f < 1
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d15_w0_1_ok (by omega) hwm_0 hd4
                                                  · 
                                                    by_cases hwm_1 : w4f < 2
                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d15_w1_2_ok (by omega) hwm_1 hd4
                                                    · 
                                                      by_cases hwm_2 : w4f < 3
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d15_w2_3_ok (by omega) hwm_2 hd4
                                                      · 
                                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_169_h15_d15_w3_4_ok (by omega) hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · 
    by_cases hhm_0 : hmask < 4
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_170_h0_4_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · 
      by_cases hhm_1 : hmask < 7
      · exact comboI2CertOk_of_checkPartI2CertRange partI2_170_h4_7_ok (by omega) hhm_1 hdm hsub hw4 hd4
      · 
        by_cases hhm_2 : hmask < 8
        · have hhmeq : hmask = 7 := by simp at hhm hdm hw4 hd4; omega
          subst hhmeq
          by_cases hdm_0 : dmask < 5
          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h7_d0_5_ok (by omega) hdm_0 hsub hw4 hd4
          · 
            by_cases hdm_1 : dmask < 6
            · have hdmeq : dmask = 5 := by simp at hhm hdm hw4 hd4; omega
              subst hdmeq
              by_cases hwm_0 : w4f < 1
              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h7_d5_w0_1_ok (by omega) hwm_0 hd4
              · 
                by_cases hwm_1 : w4f < 2
                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h7_d5_w1_2_ok (by omega) hwm_1 hd4
                · 
                  by_cases hwm_2 : w4f < 3
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h7_d5_w2_3_ok (by omega) hwm_2 hd4
                  · 
                    by_cases hwm_3 : w4f < 4
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h7_d5_w3_4_ok (by omega) hwm_3 hd4
                    · 
                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h7_d5_w4_5_ok (by omega) hw4 hd4
            · 
              by_cases hdm_2 : dmask < 7
              · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h7_d6_7_ok (by omega) hdm_2 hsub hw4 hd4
              · 
                by_cases hdm_3 : dmask < 8
                · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
                  subst hdmeq
                  by_cases hwm_0 : w4f < 1
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h7_d7_w0_1_ok (by omega) hwm_0 hd4
                  · 
                    by_cases hwm_1 : w4f < 2
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h7_d7_w1_2_ok (by omega) hwm_1 hd4
                    · 
                      by_cases hwm_2 : w4f < 3
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h7_d7_w2_3_ok (by omega) hwm_2 hd4
                      · 
                        by_cases hwm_3 : w4f < 4
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h7_d7_w3_4_ok (by omega) hwm_3 hd4
                        · 
                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h7_d7_w4_5_ok (by omega) hw4 hd4
                · 
                  exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h7_d8_32_ok (by omega) hdm hsub hw4 hd4
        · 
          by_cases hhm_3 : hmask < 11
          · exact comboI2CertOk_of_checkPartI2CertRange partI2_170_h8_11_ok (by omega) hhm_3 hdm hsub hw4 hd4
          · 
            by_cases hhm_4 : hmask < 12
            · have hhmeq : hmask = 11 := by simp at hhm hdm hw4 hd4; omega
              subst hhmeq
              by_cases hdm_0 : dmask < 9
              · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h11_d0_9_ok (by omega) hdm_0 hsub hw4 hd4
              · 
                by_cases hdm_1 : dmask < 10
                · have hdmeq : dmask = 9 := by simp at hhm hdm hw4 hd4; omega
                  subst hdmeq
                  by_cases hwm_0 : w4f < 1
                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h11_d9_w0_1_ok (by omega) hwm_0 hd4
                  · 
                    by_cases hwm_1 : w4f < 2
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h11_d9_w1_2_ok (by omega) hwm_1 hd4
                    · 
                      by_cases hwm_2 : w4f < 3
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h11_d9_w2_3_ok (by omega) hwm_2 hd4
                      · 
                        by_cases hwm_3 : w4f < 4
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h11_d9_w3_4_ok (by omega) hwm_3 hd4
                        · 
                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h11_d9_w4_5_ok (by omega) hw4 hd4
                · 
                  by_cases hdm_2 : dmask < 11
                  · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h11_d10_11_ok (by omega) hdm_2 hsub hw4 hd4
                  · 
                    by_cases hdm_3 : dmask < 12
                    · have hdmeq : dmask = 11 := by simp at hhm hdm hw4 hd4; omega
                      subst hdmeq
                      by_cases hwm_0 : w4f < 1
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h11_d11_w0_1_ok (by omega) hwm_0 hd4
                      · 
                        by_cases hwm_1 : w4f < 2
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h11_d11_w1_2_ok (by omega) hwm_1 hd4
                        · 
                          by_cases hwm_2 : w4f < 3
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h11_d11_w2_3_ok (by omega) hwm_2 hd4
                          · 
                            by_cases hwm_3 : w4f < 4
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h11_d11_w3_4_ok (by omega) hwm_3 hd4
                            · 
                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h11_d11_w4_5_ok (by omega) hw4 hd4
                    · 
                      exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h11_d12_32_ok (by omega) hdm hsub hw4 hd4
            · 
              by_cases hhm_5 : hmask < 13
              · have hhmeq : hmask = 12 := by simp at hhm hdm hw4 hd4; omega
                subst hhmeq
                by_cases hdm_0 : dmask < 12
                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h12_d0_12_ok (by omega) hdm_0 hsub hw4 hd4
                · 
                  by_cases hdm_1 : dmask < 13
                  · have hdmeq : dmask = 12 := by simp at hhm hdm hw4 hd4; omega
                    subst hdmeq
                    by_cases hwm_0 : w4f < 1
                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h12_d12_w0_1_ok (by omega) hwm_0 hd4
                    · 
                      by_cases hwm_1 : w4f < 2
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h12_d12_w1_2_ok (by omega) hwm_1 hd4
                      · 
                        by_cases hwm_2 : w4f < 3
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h12_d12_w2_3_ok (by omega) hwm_2 hd4
                        · 
                          by_cases hwm_3 : w4f < 4
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h12_d12_w3_4_ok (by omega) hwm_3 hd4
                          · 
                            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h12_d12_w4_5_ok (by omega) hw4 hd4
                  · 
                    exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h12_d13_32_ok (by omega) hdm hsub hw4 hd4
              · 
                by_cases hhm_6 : hmask < 14
                · have hhmeq : hmask = 13 := by simp at hhm hdm hw4 hd4; omega
                  subst hhmeq
                  by_cases hdm_0 : dmask < 12
                  · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h13_d0_12_ok (by omega) hdm_0 hsub hw4 hd4
                  · 
                    by_cases hdm_1 : dmask < 13
                    · have hdmeq : dmask = 12 := by simp at hhm hdm hw4 hd4; omega
                      subst hdmeq
                      by_cases hwm_0 : w4f < 1
                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h13_d12_w0_1_ok (by omega) hwm_0 hd4
                      · 
                        by_cases hwm_1 : w4f < 2
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h13_d12_w1_2_ok (by omega) hwm_1 hd4
                        · 
                          by_cases hwm_2 : w4f < 3
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h13_d12_w2_3_ok (by omega) hwm_2 hd4
                          · 
                            by_cases hwm_3 : w4f < 4
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h13_d12_w3_4_ok (by omega) hwm_3 hd4
                            · 
                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h13_d12_w4_5_ok (by omega) hw4 hd4
                    · 
                      by_cases hdm_2 : dmask < 14
                      · have hdmeq : dmask = 13 := by simp at hhm hdm hw4 hd4; omega
                        subst hdmeq
                        by_cases hwm_0 : w4f < 1
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h13_d13_w0_1_ok (by omega) hwm_0 hd4
                        · 
                          by_cases hwm_1 : w4f < 2
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h13_d13_w1_2_ok (by omega) hwm_1 hd4
                          · 
                            by_cases hwm_2 : w4f < 3
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h13_d13_w2_3_ok (by omega) hwm_2 hd4
                            · 
                              by_cases hwm_3 : w4f < 4
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h13_d13_w3_4_ok (by omega) hwm_3 hd4
                              · 
                                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h13_d13_w4_5_ok (by omega) hw4 hd4
                      · 
                        exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h13_d14_32_ok (by omega) hdm hsub hw4 hd4
                · 
                  by_cases hhm_7 : hmask < 15
                  · have hhmeq : hmask = 14 := by simp at hhm hdm hw4 hd4; omega
                    subst hhmeq
                    by_cases hdm_0 : dmask < 4
                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h14_d0_4_ok (by omega) hdm_0 hsub hw4 hd4
                    · 
                      by_cases hdm_1 : dmask < 5
                      · have hdmeq : dmask = 4 := by simp at hhm hdm hw4 hd4; omega
                        subst hdmeq
                        by_cases hwm_0 : w4f < 1
                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d4_w0_1_ok (by omega) hwm_0 hd4
                        · 
                          by_cases hwm_1 : w4f < 2
                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d4_w1_2_ok (by omega) hwm_1 hd4
                          · 
                            by_cases hwm_2 : w4f < 3
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d4_w2_3_ok (by omega) hwm_2 hd4
                            · 
                              by_cases hwm_3 : w4f < 4
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d4_w3_4_ok (by omega) hwm_3 hd4
                              · 
                                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d4_w4_5_ok (by omega) hw4 hd4
                      · 
                        by_cases hdm_2 : dmask < 6
                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h14_d5_6_ok (by omega) hdm_2 hsub hw4 hd4
                        · 
                          by_cases hdm_3 : dmask < 7
                          · have hdmeq : dmask = 6 := by simp at hhm hdm hw4 hd4; omega
                            subst hdmeq
                            by_cases hwm_0 : w4f < 1
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d6_w0_1_ok (by omega) hwm_0 hd4
                            · 
                              by_cases hwm_1 : w4f < 2
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d6_w1_2_ok (by omega) hwm_1 hd4
                              · 
                                by_cases hwm_2 : w4f < 3
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d6_w2_3_ok (by omega) hwm_2 hd4
                                · 
                                  by_cases hwm_3 : w4f < 4
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d6_w3_4_ok (by omega) hwm_3 hd4
                                  · 
                                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d6_w4_5_ok (by omega) hw4 hd4
                          · 
                            by_cases hdm_4 : dmask < 8
                            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h14_d7_8_ok (by omega) hdm_4 hsub hw4 hd4
                            · 
                              by_cases hdm_5 : dmask < 9
                              · have hdmeq : dmask = 8 := by simp at hhm hdm hw4 hd4; omega
                                subst hdmeq
                                by_cases hwm_0 : w4f < 1
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d8_w0_1_ok (by omega) hwm_0 hd4
                                · 
                                  by_cases hwm_1 : w4f < 2
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d8_w1_2_ok (by omega) hwm_1 hd4
                                  · 
                                    by_cases hwm_2 : w4f < 3
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d8_w2_3_ok (by omega) hwm_2 hd4
                                    · 
                                      by_cases hwm_3 : w4f < 4
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d8_w3_4_ok (by omega) hwm_3 hd4
                                      · 
                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d8_w4_5_ok (by omega) hw4 hd4
                              · 
                                by_cases hdm_6 : dmask < 10
                                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h14_d9_10_ok (by omega) hdm_6 hsub hw4 hd4
                                · 
                                  by_cases hdm_7 : dmask < 11
                                  · have hdmeq : dmask = 10 := by simp at hhm hdm hw4 hd4; omega
                                    subst hdmeq
                                    by_cases hwm_0 : w4f < 1
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d10_w0_1_ok (by omega) hwm_0 hd4
                                    · 
                                      by_cases hwm_1 : w4f < 2
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d10_w1_2_ok (by omega) hwm_1 hd4
                                      · 
                                        by_cases hwm_2 : w4f < 3
                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d10_w2_3_ok (by omega) hwm_2 hd4
                                        · 
                                          by_cases hwm_3 : w4f < 4
                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d10_w3_4_ok (by omega) hwm_3 hd4
                                          · 
                                            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d10_w4_5_ok (by omega) hw4 hd4
                                  · 
                                    by_cases hdm_8 : dmask < 12
                                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h14_d11_12_ok (by omega) hdm_8 hsub hw4 hd4
                                    · 
                                      by_cases hdm_9 : dmask < 13
                                      · have hdmeq : dmask = 12 := by simp at hhm hdm hw4 hd4; omega
                                        subst hdmeq
                                        by_cases hwm_0 : w4f < 1
                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d12_w0_1_ok (by omega) hwm_0 hd4
                                        · 
                                          by_cases hwm_1 : w4f < 2
                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d12_w1_2_ok (by omega) hwm_1 hd4
                                          · 
                                            by_cases hwm_2 : w4f < 3
                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d12_w2_3_ok (by omega) hwm_2 hd4
                                            · 
                                              by_cases hwm_3 : w4f < 4
                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d12_w3_4_ok (by omega) hwm_3 hd4
                                              · 
                                                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d12_w4_5_ok (by omega) hw4 hd4
                                      · 
                                        by_cases hdm_10 : dmask < 14
                                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h14_d13_14_ok (by omega) hdm_10 hsub hw4 hd4
                                        · 
                                          by_cases hdm_11 : dmask < 15
                                          · have hdmeq : dmask = 14 := by simp at hhm hdm hw4 hd4; omega
                                            subst hdmeq
                                            by_cases hwm_0 : w4f < 1
                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d14_w0_1_ok (by omega) hwm_0 hd4
                                            · 
                                              by_cases hwm_1 : w4f < 2
                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d14_w1_2_ok (by omega) hwm_1 hd4
                                              · 
                                                by_cases hwm_2 : w4f < 3
                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d14_w2_3_ok (by omega) hwm_2 hd4
                                                · 
                                                  by_cases hwm_3 : w4f < 4
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d14_w3_4_ok (by omega) hwm_3 hd4
                                                  · 
                                                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h14_d14_w4_5_ok (by omega) hw4 hd4
                                          · 
                                            exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h14_d15_32_ok (by omega) hdm hsub hw4 hd4
                  · 
                    by_cases hhm_8 : hmask < 16
                    · have hhmeq : hmask = 15 := by simp at hhm hdm hw4 hd4; omega
                      subst hhmeq
                      by_cases hdm_0 : dmask < 2
                      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h15_d0_2_ok (by omega) hdm_0 hsub hw4 hd4
                      · 
                        by_cases hdm_1 : dmask < 3
                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h15_d2_3_ok (by omega) hdm_1 hsub hw4 hd4
                        · 
                          by_cases hdm_2 : dmask < 4
                          · have hdmeq : dmask = 3 := by simp at hhm hdm hw4 hd4; omega
                            subst hdmeq
                            by_cases hwm_0 : w4f < 1
                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d3_w0_1_ok (by omega) hwm_0 hd4
                            · 
                              by_cases hwm_1 : w4f < 2
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d3_w1_2_ok (by omega) hwm_1 hd4
                              · 
                                by_cases hwm_2 : w4f < 3
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d3_w2_3_ok (by omega) hwm_2 hd4
                                · 
                                  by_cases hwm_3 : w4f < 4
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d3_w3_4_ok (by omega) hwm_3 hd4
                                  · 
                                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d3_w4_5_ok (by omega) hw4 hd4
                          · 
                            by_cases hdm_3 : dmask < 5
                            · have hdmeq : dmask = 4 := by simp at hhm hdm hw4 hd4; omega
                              subst hdmeq
                              by_cases hwm_0 : w4f < 1
                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d4_w0_1_ok (by omega) hwm_0 hd4
                              · 
                                by_cases hwm_1 : w4f < 2
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d4_w1_2_ok (by omega) hwm_1 hd4
                                · 
                                  by_cases hwm_2 : w4f < 3
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d4_w2_3_ok (by omega) hwm_2 hd4
                                  · 
                                    by_cases hwm_3 : w4f < 4
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d4_w3_4_ok (by omega) hwm_3 hd4
                                    · 
                                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d4_w4_5_ok (by omega) hw4 hd4
                            · 
                              by_cases hdm_4 : dmask < 6
                              · have hdmeq : dmask = 5 := by simp at hhm hdm hw4 hd4; omega
                                subst hdmeq
                                by_cases hwm_0 : w4f < 1
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d5_w0_1_ok (by omega) hwm_0 hd4
                                · 
                                  by_cases hwm_1 : w4f < 2
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d5_w1_2_ok (by omega) hwm_1 hd4
                                  · 
                                    by_cases hwm_2 : w4f < 3
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d5_w2_3_ok (by omega) hwm_2 hd4
                                    · 
                                      by_cases hwm_3 : w4f < 4
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d5_w3_4_ok (by omega) hwm_3 hd4
                                      · 
                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d5_w4_5_ok (by omega) hw4 hd4
                              · 
                                by_cases hdm_5 : dmask < 7
                                · have hdmeq : dmask = 6 := by simp at hhm hdm hw4 hd4; omega
                                  subst hdmeq
                                  by_cases hwm_0 : w4f < 1
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d6_w0_1_ok (by omega) hwm_0 hd4
                                  · 
                                    by_cases hwm_1 : w4f < 2
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d6_w1_2_ok (by omega) hwm_1 hd4
                                    · 
                                      by_cases hwm_2 : w4f < 3
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d6_w2_3_ok (by omega) hwm_2 hd4
                                      · 
                                        by_cases hwm_3 : w4f < 4
                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d6_w3_4_ok (by omega) hwm_3 hd4
                                        · 
                                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d6_w4_5_ok (by omega) hw4 hd4
                                · 
                                  by_cases hdm_6 : dmask < 8
                                  · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
                                    subst hdmeq
                                    by_cases hwm_0 : w4f < 1
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d7_w0_1_ok (by omega) hwm_0 hd4
                                    · 
                                      by_cases hwm_1 : w4f < 2
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d7_w1_2_ok (by omega) hwm_1 hd4
                                      · 
                                        by_cases hwm_2 : w4f < 3
                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d7_w2_3_ok (by omega) hwm_2 hd4
                                        · 
                                          by_cases hwm_3 : w4f < 4
                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d7_w3_4_ok (by omega) hwm_3 hd4
                                          · 
                                            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d7_w4_5_ok (by omega) hw4 hd4
                                  · 
                                    by_cases hdm_7 : dmask < 9
                                    · have hdmeq : dmask = 8 := by simp at hhm hdm hw4 hd4; omega
                                      subst hdmeq
                                      by_cases hwm_0 : w4f < 1
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d8_w0_1_ok (by omega) hwm_0 hd4
                                      · 
                                        by_cases hwm_1 : w4f < 2
                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d8_w1_2_ok (by omega) hwm_1 hd4
                                        · 
                                          by_cases hwm_2 : w4f < 3
                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d8_w2_3_ok (by omega) hwm_2 hd4
                                          · 
                                            by_cases hwm_3 : w4f < 4
                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d8_w3_4_ok (by omega) hwm_3 hd4
                                            · 
                                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d8_w4_5_ok (by omega) hw4 hd4
                                    · 
                                      by_cases hdm_8 : dmask < 10
                                      · have hdmeq : dmask = 9 := by simp at hhm hdm hw4 hd4; omega
                                        subst hdmeq
                                        by_cases hwm_0 : w4f < 1
                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d9_w0_1_ok (by omega) hwm_0 hd4
                                        · 
                                          by_cases hwm_1 : w4f < 2
                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d9_w1_2_ok (by omega) hwm_1 hd4
                                          · 
                                            by_cases hwm_2 : w4f < 3
                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d9_w2_3_ok (by omega) hwm_2 hd4
                                            · 
                                              by_cases hwm_3 : w4f < 4
                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d9_w3_4_ok (by omega) hwm_3 hd4
                                              · 
                                                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d9_w4_5_ok (by omega) hw4 hd4
                                      · 
                                        by_cases hdm_9 : dmask < 11
                                        · have hdmeq : dmask = 10 := by simp at hhm hdm hw4 hd4; omega
                                          subst hdmeq
                                          by_cases hwm_0 : w4f < 1
                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d10_w0_1_ok (by omega) hwm_0 hd4
                                          · 
                                            by_cases hwm_1 : w4f < 2
                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d10_w1_2_ok (by omega) hwm_1 hd4
                                            · 
                                              by_cases hwm_2 : w4f < 3
                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d10_w2_3_ok (by omega) hwm_2 hd4
                                              · 
                                                by_cases hwm_3 : w4f < 4
                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d10_w3_4_ok (by omega) hwm_3 hd4
                                                · 
                                                  exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d10_w4_5_ok (by omega) hw4 hd4
                                        · 
                                          by_cases hdm_10 : dmask < 12
                                          · have hdmeq : dmask = 11 := by simp at hhm hdm hw4 hd4; omega
                                            subst hdmeq
                                            by_cases hwm_0 : w4f < 1
                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d11_w0_1_ok (by omega) hwm_0 hd4
                                            · 
                                              by_cases hwm_1 : w4f < 2
                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d11_w1_2_ok (by omega) hwm_1 hd4
                                              · 
                                                by_cases hwm_2 : w4f < 3
                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d11_w2_3_ok (by omega) hwm_2 hd4
                                                · 
                                                  by_cases hwm_3 : w4f < 4
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d11_w3_4_ok (by omega) hwm_3 hd4
                                                  · 
                                                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d11_w4_5_ok (by omega) hw4 hd4
                                          · 
                                            by_cases hdm_11 : dmask < 13
                                            · have hdmeq : dmask = 12 := by simp at hhm hdm hw4 hd4; omega
                                              subst hdmeq
                                              by_cases hwm_0 : w4f < 1
                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d12_w0_1_ok (by omega) hwm_0 hd4
                                              · 
                                                by_cases hwm_1 : w4f < 2
                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d12_w1_2_ok (by omega) hwm_1 hd4
                                                · 
                                                  by_cases hwm_2 : w4f < 3
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d12_w2_3_ok (by omega) hwm_2 hd4
                                                  · 
                                                    by_cases hwm_3 : w4f < 4
                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d12_w3_4_ok (by omega) hwm_3 hd4
                                                    · 
                                                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d12_w4_5_ok (by omega) hw4 hd4
                                            · 
                                              by_cases hdm_12 : dmask < 14
                                              · have hdmeq : dmask = 13 := by simp at hhm hdm hw4 hd4; omega
                                                subst hdmeq
                                                by_cases hwm_0 : w4f < 1
                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d13_w0_1_ok (by omega) hwm_0 hd4
                                                · 
                                                  by_cases hwm_1 : w4f < 2
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d13_w1_2_ok (by omega) hwm_1 hd4
                                                  · 
                                                    by_cases hwm_2 : w4f < 3
                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d13_w2_3_ok (by omega) hwm_2 hd4
                                                    · 
                                                      by_cases hwm_3 : w4f < 4
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d13_w3_4_ok (by omega) hwm_3 hd4
                                                      · 
                                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d13_w4_5_ok (by omega) hw4 hd4
                                              · 
                                                by_cases hdm_13 : dmask < 15
                                                · have hdmeq : dmask = 14 := by simp at hhm hdm hw4 hd4; omega
                                                  subst hdmeq
                                                  by_cases hwm_0 : w4f < 1
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d14_w0_1_ok (by omega) hwm_0 hd4
                                                  · 
                                                    by_cases hwm_1 : w4f < 2
                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d14_w1_2_ok (by omega) hwm_1 hd4
                                                    · 
                                                      by_cases hwm_2 : w4f < 3
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d14_w2_3_ok (by omega) hwm_2 hd4
                                                      · 
                                                        by_cases hwm_3 : w4f < 4
                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d14_w3_4_ok (by omega) hwm_3 hd4
                                                        · 
                                                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h15_d14_w4_5_ok (by omega) hw4 hd4
                                                · 
                                                  by_cases hdm_14 : dmask < 16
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
                      by_cases hhm_9 : hmask < 20
                      · exact comboI2CertOk_of_checkPartI2CertRange partI2_170_h16_20_ok (by omega) hhm_9 hdm hsub hw4 hd4
                      · 
                        by_cases hhm_10 : hmask < 21
                        · exact comboI2CertOk_of_checkPartI2CertRange partI2_170_h20_21_ok (by omega) hhm_10 hdm hsub hw4 hd4
                        · 
                          by_cases hhm_11 : hmask < 22
                          · have hhmeq : hmask = 21 := by simp at hhm hdm hw4 hd4; omega
                            subst hhmeq
                            by_cases hdm_0 : dmask < 5
                            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h21_d0_5_ok (by omega) hdm_0 hsub hw4 hd4
                            · 
                              by_cases hdm_1 : dmask < 6
                              · have hdmeq : dmask = 5 := by simp at hhm hdm hw4 hd4; omega
                                subst hdmeq
                                by_cases hwm_0 : w4f < 1
                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h21_d5_w0_1_ok (by omega) hwm_0 hd4
                                · 
                                  by_cases hwm_1 : w4f < 2
                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h21_d5_w1_2_ok (by omega) hwm_1 hd4
                                  · 
                                    by_cases hwm_2 : w4f < 3
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h21_d5_w2_3_ok (by omega) hwm_2 hd4
                                    · 
                                      by_cases hwm_3 : w4f < 4
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h21_d5_w3_4_ok (by omega) hwm_3 hd4
                                      · 
                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h21_d5_w4_5_ok (by omega) hw4 hd4
                              · 
                                by_cases hdm_2 : dmask < 21
                                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h21_d6_21_ok (by omega) hdm_2 hsub hw4 hd4
                                · 
                                  by_cases hdm_3 : dmask < 22
                                  · have hdmeq : dmask = 21 := by simp at hhm hdm hw4 hd4; omega
                                    subst hdmeq
                                    by_cases hwm_0 : w4f < 1
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h21_d21_w0_1_ok (by omega) hwm_0 hd4
                                    · 
                                      by_cases hwm_1 : w4f < 2
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h21_d21_w1_2_ok (by omega) hwm_1 hd4
                                      · 
                                        by_cases hwm_2 : w4f < 3
                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h21_d21_w2_3_ok (by omega) hwm_2 hd4
                                        · 
                                          by_cases hwm_3 : w4f < 4
                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h21_d21_w3_4_ok (by omega) hwm_3 hd4
                                          · 
                                            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h21_d21_w4_5_ok (by omega) hw4 hd4
                                  · 
                                    exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h21_d22_32_ok (by omega) hdm hsub hw4 hd4
                          · 
                            by_cases hhm_12 : hmask < 23
                            · have hhmeq : hmask = 22 := by simp at hhm hdm hw4 hd4; omega
                              subst hhmeq
                              by_cases hdm_0 : dmask < 6
                              · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h22_d0_6_ok (by omega) hdm_0 hsub hw4 hd4
                              · 
                                by_cases hdm_1 : dmask < 20
                                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h22_d6_20_ok (by omega) hdm_1 hsub hw4 hd4
                                · 
                                  by_cases hdm_2 : dmask < 22
                                  · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h22_d20_22_ok (by omega) hdm_2 hsub hw4 hd4
                                  · 
                                    by_cases hdm_3 : dmask < 23
                                    · have hdmeq : dmask = 22 := by simp at hhm hdm hw4 hd4; omega
                                      subst hdmeq
                                      by_cases hwm_0 : w4f < 1
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h22_d22_w0_1_ok (by omega) hwm_0 hd4
                                      · 
                                        by_cases hwm_1 : w4f < 2
                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h22_d22_w1_2_ok (by omega) hwm_1 hd4
                                        · 
                                          by_cases hwm_2 : w4f < 3
                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h22_d22_w2_3_ok (by omega) hwm_2 hd4
                                          · 
                                            by_cases hwm_3 : w4f < 4
                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h22_d22_w3_4_ok (by omega) hwm_3 hd4
                                            · 
                                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h22_d22_w4_5_ok (by omega) hw4 hd4
                                    · 
                                      exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h22_d23_32_ok (by omega) hdm hsub hw4 hd4
                            · 
                              by_cases hhm_13 : hmask < 24
                              · have hhmeq : hmask = 23 := by simp at hhm hdm hw4 hd4; omega
                                subst hhmeq
                                by_cases hdm_0 : dmask < 3
                                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h23_d0_3_ok (by omega) hdm_0 hsub hw4 hd4
                                · 
                                  by_cases hdm_1 : dmask < 4
                                  · have hdmeq : dmask = 3 := by simp at hhm hdm hw4 hd4; omega
                                    subst hdmeq
                                    by_cases hwm_0 : w4f < 1
                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d3_w0_1_ok (by omega) hwm_0 hd4
                                    · 
                                      by_cases hwm_1 : w4f < 2
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d3_w1_2_ok (by omega) hwm_1 hd4
                                      · 
                                        by_cases hwm_2 : w4f < 3
                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d3_w2_3_ok (by omega) hwm_2 hd4
                                        · 
                                          by_cases hwm_3 : w4f < 4
                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d3_w3_4_ok (by omega) hwm_3 hd4
                                          · 
                                            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d3_w4_5_ok (by omega) hw4 hd4
                                  · 
                                    by_cases hdm_2 : dmask < 5
                                    · have hdmeq : dmask = 4 := by simp at hhm hdm hw4 hd4; omega
                                      subst hdmeq
                                      by_cases hwm_0 : w4f < 1
                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d4_w0_1_ok (by omega) hwm_0 hd4
                                      · 
                                        by_cases hwm_1 : w4f < 2
                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d4_w1_2_ok (by omega) hwm_1 hd4
                                        · 
                                          by_cases hwm_2 : w4f < 3
                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d4_w2_3_ok (by omega) hwm_2 hd4
                                          · 
                                            by_cases hwm_3 : w4f < 4
                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d4_w3_4_ok (by omega) hwm_3 hd4
                                            · 
                                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d4_w4_5_ok (by omega) hw4 hd4
                                    · 
                                      by_cases hdm_3 : dmask < 6
                                      · have hdmeq : dmask = 5 := by simp at hhm hdm hw4 hd4; omega
                                        subst hdmeq
                                        by_cases hwm_0 : w4f < 1
                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d5_w0_1_ok (by omega) hwm_0 hd4
                                        · 
                                          by_cases hwm_1 : w4f < 2
                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d5_w1_2_ok (by omega) hwm_1 hd4
                                          · 
                                            by_cases hwm_2 : w4f < 3
                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d5_w2_3_ok (by omega) hwm_2 hd4
                                            · 
                                              by_cases hwm_3 : w4f < 4
                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d5_w3_4_ok (by omega) hwm_3 hd4
                                              · 
                                                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d5_w4_5_ok (by omega) hw4 hd4
                                      · 
                                        by_cases hdm_4 : dmask < 7
                                        · have hdmeq : dmask = 6 := by simp at hhm hdm hw4 hd4; omega
                                          subst hdmeq
                                          by_cases hwm_0 : w4f < 1
                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d6_w0_1_ok (by omega) hwm_0 hd4
                                          · 
                                            by_cases hwm_1 : w4f < 2
                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d6_w1_2_ok (by omega) hwm_1 hd4
                                            · 
                                              by_cases hwm_2 : w4f < 3
                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d6_w2_3_ok (by omega) hwm_2 hd4
                                              · 
                                                by_cases hwm_3 : w4f < 4
                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d6_w3_4_ok (by omega) hwm_3 hd4
                                                · 
                                                  exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d6_w4_5_ok (by omega) hw4 hd4
                                        · 
                                          by_cases hdm_5 : dmask < 8
                                          · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
                                            subst hdmeq
                                            by_cases hwm_0 : w4f < 1
                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d7_w0_1_ok (by omega) hwm_0 hd4
                                            · 
                                              by_cases hwm_1 : w4f < 2
                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d7_w1_2_ok (by omega) hwm_1 hd4
                                              · 
                                                by_cases hwm_2 : w4f < 3
                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d7_w2_3_ok (by omega) hwm_2 hd4
                                                · 
                                                  by_cases hwm_3 : w4f < 4
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d7_w3_4_ok (by omega) hwm_3 hd4
                                                  · 
                                                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d7_w4_5_ok (by omega) hw4 hd4
                                          · 
                                            by_cases hdm_6 : dmask < 19
                                            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h23_d8_19_ok (by omega) hdm_6 hsub hw4 hd4
                                            · 
                                              by_cases hdm_7 : dmask < 20
                                              · have hdmeq : dmask = 19 := by simp at hhm hdm hw4 hd4; omega
                                                subst hdmeq
                                                by_cases hwm_0 : w4f < 1
                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d19_w0_1_ok (by omega) hwm_0 hd4
                                                · 
                                                  by_cases hwm_1 : w4f < 2
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d19_w1_2_ok (by omega) hwm_1 hd4
                                                  · 
                                                    by_cases hwm_2 : w4f < 3
                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d19_w2_3_ok (by omega) hwm_2 hd4
                                                    · 
                                                      by_cases hwm_3 : w4f < 4
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d19_w3_4_ok (by omega) hwm_3 hd4
                                                      · 
                                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d19_w4_5_ok (by omega) hw4 hd4
                                              · 
                                                by_cases hdm_8 : dmask < 21
                                                · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h23_d20_21_ok (by omega) hdm_8 hsub hw4 hd4
                                                · 
                                                  by_cases hdm_9 : dmask < 22
                                                  · have hdmeq : dmask = 21 := by simp at hhm hdm hw4 hd4; omega
                                                    subst hdmeq
                                                    by_cases hwm_0 : w4f < 1
                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d21_w0_1_ok (by omega) hwm_0 hd4
                                                    · 
                                                      by_cases hwm_1 : w4f < 2
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d21_w1_2_ok (by omega) hwm_1 hd4
                                                      · 
                                                        by_cases hwm_2 : w4f < 3
                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d21_w2_3_ok (by omega) hwm_2 hd4
                                                        · 
                                                          by_cases hwm_3 : w4f < 4
                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d21_w3_4_ok (by omega) hwm_3 hd4
                                                          · 
                                                            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d21_w4_5_ok (by omega) hw4 hd4
                                                  · 
                                                    by_cases hdm_10 : dmask < 23
                                                    · have hdmeq : dmask = 22 := by simp at hhm hdm hw4 hd4; omega
                                                      subst hdmeq
                                                      by_cases hwm_0 : w4f < 1
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d22_w0_1_ok (by omega) hwm_0 hd4
                                                      · 
                                                        by_cases hwm_1 : w4f < 2
                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d22_w1_2_ok (by omega) hwm_1 hd4
                                                        · 
                                                          by_cases hwm_2 : w4f < 3
                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d22_w2_3_ok (by omega) hwm_2 hd4
                                                          · 
                                                            by_cases hwm_3 : w4f < 4
                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d22_w3_4_ok (by omega) hwm_3 hd4
                                                            · 
                                                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d22_w4_5_ok (by omega) hw4 hd4
                                                    · 
                                                      by_cases hdm_11 : dmask < 24
                                                      · have hdmeq : dmask = 23 := by simp at hhm hdm hw4 hd4; omega
                                                        subst hdmeq
                                                        by_cases hwm_0 : w4f < 1
                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d23_w0_1_ok (by omega) hwm_0 hd4
                                                        · 
                                                          by_cases hwm_1 : w4f < 2
                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d23_w1_2_ok (by omega) hwm_1 hd4
                                                          · 
                                                            by_cases hwm_2 : w4f < 3
                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d23_w2_3_ok (by omega) hwm_2 hd4
                                                            · 
                                                              by_cases hwm_3 : w4f < 4
                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d23_w3_4_ok (by omega) hwm_3 hd4
                                                              · 
                                                                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h23_d23_w4_5_ok (by omega) hw4 hd4
                                                      · 
                                                        exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h23_d24_32_ok (by omega) hdm hsub hw4 hd4
                              · 
                                by_cases hhm_14 : hmask < 25
                                · exact comboI2CertOk_of_checkPartI2CertRange partI2_170_h24_25_ok (by omega) hhm_14 hdm hsub hw4 hd4
                                · 
                                  by_cases hhm_15 : hmask < 26
                                  · have hhmeq : hmask = 25 := by simp at hhm hdm hw4 hd4; omega
                                    subst hhmeq
                                    by_cases hdm_0 : dmask < 9
                                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h25_d0_9_ok (by omega) hdm_0 hsub hw4 hd4
                                    · 
                                      by_cases hdm_1 : dmask < 10
                                      · have hdmeq : dmask = 9 := by simp at hhm hdm hw4 hd4; omega
                                        subst hdmeq
                                        by_cases hwm_0 : w4f < 1
                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h25_d9_w0_1_ok (by omega) hwm_0 hd4
                                        · 
                                          by_cases hwm_1 : w4f < 2
                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h25_d9_w1_2_ok (by omega) hwm_1 hd4
                                          · 
                                            by_cases hwm_2 : w4f < 3
                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h25_d9_w2_3_ok (by omega) hwm_2 hd4
                                            · 
                                              by_cases hwm_3 : w4f < 4
                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h25_d9_w3_4_ok (by omega) hwm_3 hd4
                                              · 
                                                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h25_d9_w4_5_ok (by omega) hw4 hd4
                                      · 
                                        by_cases hdm_2 : dmask < 25
                                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h25_d10_25_ok (by omega) hdm_2 hsub hw4 hd4
                                        · 
                                          by_cases hdm_3 : dmask < 26
                                          · have hdmeq : dmask = 25 := by simp at hhm hdm hw4 hd4; omega
                                            subst hdmeq
                                            by_cases hwm_0 : w4f < 1
                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h25_d25_w0_1_ok (by omega) hwm_0 hd4
                                            · 
                                              by_cases hwm_1 : w4f < 2
                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h25_d25_w1_2_ok (by omega) hwm_1 hd4
                                              · 
                                                by_cases hwm_2 : w4f < 3
                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h25_d25_w2_3_ok (by omega) hwm_2 hd4
                                                · 
                                                  by_cases hwm_3 : w4f < 4
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h25_d25_w3_4_ok (by omega) hwm_3 hd4
                                                  · 
                                                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h25_d25_w4_5_ok (by omega) hw4 hd4
                                          · 
                                            exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h25_d26_32_ok (by omega) hdm hsub hw4 hd4
                                  · 
                                    by_cases hhm_16 : hmask < 27
                                    · have hhmeq : hmask = 26 := by simp at hhm hdm hw4 hd4; omega
                                      subst hhmeq
                                      by_cases hdm_0 : dmask < 10
                                      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h26_d0_10_ok (by omega) hdm_0 hsub hw4 hd4
                                      · 
                                        by_cases hdm_1 : dmask < 24
                                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h26_d10_24_ok (by omega) hdm_1 hsub hw4 hd4
                                        · 
                                          by_cases hdm_2 : dmask < 26
                                          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h26_d24_26_ok (by omega) hdm_2 hsub hw4 hd4
                                          · 
                                            by_cases hdm_3 : dmask < 27
                                            · have hdmeq : dmask = 26 := by simp at hhm hdm hw4 hd4; omega
                                              subst hdmeq
                                              by_cases hwm_0 : w4f < 1
                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h26_d26_w0_1_ok (by omega) hwm_0 hd4
                                              · 
                                                by_cases hwm_1 : w4f < 2
                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h26_d26_w1_2_ok (by omega) hwm_1 hd4
                                                · 
                                                  by_cases hwm_2 : w4f < 3
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h26_d26_w2_3_ok (by omega) hwm_2 hd4
                                                  · 
                                                    by_cases hwm_3 : w4f < 4
                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h26_d26_w3_4_ok (by omega) hwm_3 hd4
                                                    · 
                                                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h26_d26_w4_5_ok (by omega) hw4 hd4
                                            · 
                                              exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h26_d27_32_ok (by omega) hdm hsub hw4 hd4
                                    · 
                                      by_cases hhm_17 : hmask < 28
                                      · have hhmeq : hmask = 27 := by simp at hhm hdm hw4 hd4; omega
                                        subst hhmeq
                                        by_cases hdm_0 : dmask < 3
                                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h27_d0_3_ok (by omega) hdm_0 hsub hw4 hd4
                                        · 
                                          by_cases hdm_1 : dmask < 4
                                          · have hdmeq : dmask = 3 := by simp at hhm hdm hw4 hd4; omega
                                            subst hdmeq
                                            by_cases hwm_0 : w4f < 1
                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d3_w0_1_ok (by omega) hwm_0 hd4
                                            · 
                                              by_cases hwm_1 : w4f < 2
                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d3_w1_2_ok (by omega) hwm_1 hd4
                                              · 
                                                by_cases hwm_2 : w4f < 3
                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d3_w2_3_ok (by omega) hwm_2 hd4
                                                · 
                                                  by_cases hwm_3 : w4f < 4
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d3_w3_4_ok (by omega) hwm_3 hd4
                                                  · 
                                                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d3_w4_5_ok (by omega) hw4 hd4
                                          · 
                                            by_cases hdm_2 : dmask < 8
                                            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h27_d4_8_ok (by omega) hdm_2 hsub hw4 hd4
                                            · 
                                              by_cases hdm_3 : dmask < 9
                                              · have hdmeq : dmask = 8 := by simp at hhm hdm hw4 hd4; omega
                                                subst hdmeq
                                                by_cases hwm_0 : w4f < 1
                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d8_w0_1_ok (by omega) hwm_0 hd4
                                                · 
                                                  by_cases hwm_1 : w4f < 2
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d8_w1_2_ok (by omega) hwm_1 hd4
                                                  · 
                                                    by_cases hwm_2 : w4f < 3
                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d8_w2_3_ok (by omega) hwm_2 hd4
                                                    · 
                                                      by_cases hwm_3 : w4f < 4
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d8_w3_4_ok (by omega) hwm_3 hd4
                                                      · 
                                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d8_w4_5_ok (by omega) hw4 hd4
                                              · 
                                                by_cases hdm_4 : dmask < 10
                                                · have hdmeq : dmask = 9 := by simp at hhm hdm hw4 hd4; omega
                                                  subst hdmeq
                                                  by_cases hwm_0 : w4f < 1
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d9_w0_1_ok (by omega) hwm_0 hd4
                                                  · 
                                                    by_cases hwm_1 : w4f < 2
                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d9_w1_2_ok (by omega) hwm_1 hd4
                                                    · 
                                                      by_cases hwm_2 : w4f < 3
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d9_w2_3_ok (by omega) hwm_2 hd4
                                                      · 
                                                        by_cases hwm_3 : w4f < 4
                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d9_w3_4_ok (by omega) hwm_3 hd4
                                                        · 
                                                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d9_w4_5_ok (by omega) hw4 hd4
                                                · 
                                                  by_cases hdm_5 : dmask < 11
                                                  · have hdmeq : dmask = 10 := by simp at hhm hdm hw4 hd4; omega
                                                    subst hdmeq
                                                    by_cases hwm_0 : w4f < 1
                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d10_w0_1_ok (by omega) hwm_0 hd4
                                                    · 
                                                      by_cases hwm_1 : w4f < 2
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d10_w1_2_ok (by omega) hwm_1 hd4
                                                      · 
                                                        by_cases hwm_2 : w4f < 3
                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d10_w2_3_ok (by omega) hwm_2 hd4
                                                        · 
                                                          by_cases hwm_3 : w4f < 4
                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d10_w3_4_ok (by omega) hwm_3 hd4
                                                          · 
                                                            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d10_w4_5_ok (by omega) hw4 hd4
                                                  · 
                                                    by_cases hdm_6 : dmask < 12
                                                    · have hdmeq : dmask = 11 := by simp at hhm hdm hw4 hd4; omega
                                                      subst hdmeq
                                                      by_cases hwm_0 : w4f < 1
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d11_w0_1_ok (by omega) hwm_0 hd4
                                                      · 
                                                        by_cases hwm_1 : w4f < 2
                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d11_w1_2_ok (by omega) hwm_1 hd4
                                                        · 
                                                          by_cases hwm_2 : w4f < 3
                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d11_w2_3_ok (by omega) hwm_2 hd4
                                                          · 
                                                            by_cases hwm_3 : w4f < 4
                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d11_w3_4_ok (by omega) hwm_3 hd4
                                                            · 
                                                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d11_w4_5_ok (by omega) hw4 hd4
                                                    · 
                                                      by_cases hdm_7 : dmask < 19
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h27_d12_19_ok (by omega) hdm_7 hsub hw4 hd4
                                                      · 
                                                        by_cases hdm_8 : dmask < 20
                                                        · have hdmeq : dmask = 19 := by simp at hhm hdm hw4 hd4; omega
                                                          subst hdmeq
                                                          by_cases hwm_0 : w4f < 1
                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d19_w0_1_ok (by omega) hwm_0 hd4
                                                          · 
                                                            by_cases hwm_1 : w4f < 2
                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d19_w1_2_ok (by omega) hwm_1 hd4
                                                            · 
                                                              by_cases hwm_2 : w4f < 3
                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d19_w2_3_ok (by omega) hwm_2 hd4
                                                              · 
                                                                by_cases hwm_3 : w4f < 4
                                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d19_w3_4_ok (by omega) hwm_3 hd4
                                                                · 
                                                                  exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d19_w4_5_ok (by omega) hw4 hd4
                                                        · 
                                                          by_cases hdm_9 : dmask < 25
                                                          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h27_d20_25_ok (by omega) hdm_9 hsub hw4 hd4
                                                          · 
                                                            by_cases hdm_10 : dmask < 26
                                                            · have hdmeq : dmask = 25 := by simp at hhm hdm hw4 hd4; omega
                                                              subst hdmeq
                                                              by_cases hwm_0 : w4f < 1
                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d25_w0_1_ok (by omega) hwm_0 hd4
                                                              · 
                                                                by_cases hwm_1 : w4f < 2
                                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d25_w1_2_ok (by omega) hwm_1 hd4
                                                                · 
                                                                  by_cases hwm_2 : w4f < 3
                                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d25_w2_3_ok (by omega) hwm_2 hd4
                                                                  · 
                                                                    by_cases hwm_3 : w4f < 4
                                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d25_w3_4_ok (by omega) hwm_3 hd4
                                                                    · 
                                                                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d25_w4_5_ok (by omega) hw4 hd4
                                                            · 
                                                              by_cases hdm_11 : dmask < 27
                                                              · have hdmeq : dmask = 26 := by simp at hhm hdm hw4 hd4; omega
                                                                subst hdmeq
                                                                by_cases hwm_0 : w4f < 1
                                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d26_w0_1_ok (by omega) hwm_0 hd4
                                                                · 
                                                                  by_cases hwm_1 : w4f < 2
                                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d26_w1_2_ok (by omega) hwm_1 hd4
                                                                  · 
                                                                    by_cases hwm_2 : w4f < 3
                                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d26_w2_3_ok (by omega) hwm_2 hd4
                                                                    · 
                                                                      by_cases hwm_3 : w4f < 4
                                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d26_w3_4_ok (by omega) hwm_3 hd4
                                                                      · 
                                                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d26_w4_5_ok (by omega) hw4 hd4
                                                              · 
                                                                by_cases hdm_12 : dmask < 28
                                                                · have hdmeq : dmask = 27 := by simp at hhm hdm hw4 hd4; omega
                                                                  subst hdmeq
                                                                  by_cases hwm_0 : w4f < 1
                                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d27_w0_1_ok (by omega) hwm_0 hd4
                                                                  · 
                                                                    by_cases hwm_1 : w4f < 2
                                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d27_w1_2_ok (by omega) hwm_1 hd4
                                                                    · 
                                                                      by_cases hwm_2 : w4f < 3
                                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d27_w2_3_ok (by omega) hwm_2 hd4
                                                                      · 
                                                                        by_cases hwm_3 : w4f < 4
                                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d27_w3_4_ok (by omega) hwm_3 hd4
                                                                        · 
                                                                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h27_d27_w4_5_ok (by omega) hw4 hd4
                                                                · 
                                                                  exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h27_d28_32_ok (by omega) hdm hsub hw4 hd4
                                      · 
                                        by_cases hhm_18 : hmask < 29
                                        · have hhmeq : hmask = 28 := by simp at hhm hdm hw4 hd4; omega
                                          subst hhmeq
                                          by_cases hdm_0 : dmask < 4
                                          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h28_d0_4_ok (by omega) hdm_0 hsub hw4 hd4
                                          · 
                                            by_cases hdm_1 : dmask < 5
                                            · have hdmeq : dmask = 4 := by simp at hhm hdm hw4 hd4; omega
                                              subst hdmeq
                                              by_cases hwm_0 : w4f < 1
                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h28_d4_w0_1_ok (by omega) hwm_0 hd4
                                              · 
                                                by_cases hwm_1 : w4f < 2
                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h28_d4_w1_2_ok (by omega) hwm_1 hd4
                                                · 
                                                  by_cases hwm_2 : w4f < 3
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h28_d4_w2_3_ok (by omega) hwm_2 hd4
                                                  · 
                                                    by_cases hwm_3 : w4f < 4
                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h28_d4_w3_4_ok (by omega) hwm_3 hd4
                                                    · 
                                                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h28_d4_w4_5_ok (by omega) hw4 hd4
                                            · 
                                              by_cases hdm_2 : dmask < 8
                                              · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h28_d5_8_ok (by omega) hdm_2 hsub hw4 hd4
                                              · 
                                                by_cases hdm_3 : dmask < 9
                                                · have hdmeq : dmask = 8 := by simp at hhm hdm hw4 hd4; omega
                                                  subst hdmeq
                                                  by_cases hwm_0 : w4f < 1
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h28_d8_w0_1_ok (by omega) hwm_0 hd4
                                                  · 
                                                    by_cases hwm_1 : w4f < 2
                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h28_d8_w1_2_ok (by omega) hwm_1 hd4
                                                    · 
                                                      by_cases hwm_2 : w4f < 3
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h28_d8_w2_3_ok (by omega) hwm_2 hd4
                                                      · 
                                                        by_cases hwm_3 : w4f < 4
                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h28_d8_w3_4_ok (by omega) hwm_3 hd4
                                                        · 
                                                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h28_d8_w4_5_ok (by omega) hw4 hd4
                                                · 
                                                  by_cases hdm_4 : dmask < 12
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h28_d9_12_ok (by omega) hdm_4 hsub hw4 hd4
                                                  · 
                                                    by_cases hdm_5 : dmask < 13
                                                    · have hdmeq : dmask = 12 := by simp at hhm hdm hw4 hd4; omega
                                                      subst hdmeq
                                                      by_cases hwm_0 : w4f < 1
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h28_d12_w0_1_ok (by omega) hwm_0 hd4
                                                      · 
                                                        by_cases hwm_1 : w4f < 2
                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h28_d12_w1_2_ok (by omega) hwm_1 hd4
                                                        · 
                                                          by_cases hwm_2 : w4f < 3
                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h28_d12_w2_3_ok (by omega) hwm_2 hd4
                                                          · 
                                                            by_cases hwm_3 : w4f < 4
                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h28_d12_w3_4_ok (by omega) hwm_3 hd4
                                                            · 
                                                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h28_d12_w4_5_ok (by omega) hw4 hd4
                                                    · 
                                                      by_cases hdm_6 : dmask < 24
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h28_d13_24_ok (by omega) hdm_6 hsub hw4 hd4
                                                      · 
                                                        by_cases hdm_7 : dmask < 28
                                                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h28_d24_28_ok (by omega) hdm_7 hsub hw4 hd4
                                                        · 
                                                          by_cases hdm_8 : dmask < 29
                                                          · have hdmeq : dmask = 28 := by simp at hhm hdm hw4 hd4; omega
                                                            subst hdmeq
                                                            by_cases hwm_0 : w4f < 1
                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h28_d28_w0_1_ok (by omega) hwm_0 hd4
                                                            · 
                                                              by_cases hwm_1 : w4f < 2
                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h28_d28_w1_2_ok (by omega) hwm_1 hd4
                                                              · 
                                                                by_cases hwm_2 : w4f < 3
                                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h28_d28_w2_3_ok (by omega) hwm_2 hd4
                                                                · 
                                                                  by_cases hwm_3 : w4f < 4
                                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h28_d28_w3_4_ok (by omega) hwm_3 hd4
                                                                  · 
                                                                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h28_d28_w4_5_ok (by omega) hw4 hd4
                                                          · 
                                                            exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h28_d29_32_ok (by omega) hdm hsub hw4 hd4
                                        · 
                                          by_cases hhm_19 : hmask < 30
                                          · have hhmeq : hmask = 29 := by simp at hhm hdm hw4 hd4; omega
                                            subst hhmeq
                                            by_cases hdm_0 : dmask < 4
                                            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h29_d0_4_ok (by omega) hdm_0 hsub hw4 hd4
                                            · 
                                              by_cases hdm_1 : dmask < 5
                                              · have hdmeq : dmask = 4 := by simp at hhm hdm hw4 hd4; omega
                                                subst hdmeq
                                                by_cases hwm_0 : w4f < 1
                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d4_w0_1_ok (by omega) hwm_0 hd4
                                                · 
                                                  by_cases hwm_1 : w4f < 2
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d4_w1_2_ok (by omega) hwm_1 hd4
                                                  · 
                                                    by_cases hwm_2 : w4f < 3
                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d4_w2_3_ok (by omega) hwm_2 hd4
                                                    · 
                                                      by_cases hwm_3 : w4f < 4
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d4_w3_4_ok (by omega) hwm_3 hd4
                                                      · 
                                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d4_w4_5_ok (by omega) hw4 hd4
                                              · 
                                                by_cases hdm_2 : dmask < 6
                                                · have hdmeq : dmask = 5 := by simp at hhm hdm hw4 hd4; omega
                                                  subst hdmeq
                                                  by_cases hwm_0 : w4f < 1
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d5_w0_1_ok (by omega) hwm_0 hd4
                                                  · 
                                                    by_cases hwm_1 : w4f < 2
                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d5_w1_2_ok (by omega) hwm_1 hd4
                                                    · 
                                                      by_cases hwm_2 : w4f < 3
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d5_w2_3_ok (by omega) hwm_2 hd4
                                                      · 
                                                        by_cases hwm_3 : w4f < 4
                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d5_w3_4_ok (by omega) hwm_3 hd4
                                                        · 
                                                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d5_w4_5_ok (by omega) hw4 hd4
                                                · 
                                                  by_cases hdm_3 : dmask < 8
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h29_d6_8_ok (by omega) hdm_3 hsub hw4 hd4
                                                  · 
                                                    by_cases hdm_4 : dmask < 9
                                                    · have hdmeq : dmask = 8 := by simp at hhm hdm hw4 hd4; omega
                                                      subst hdmeq
                                                      by_cases hwm_0 : w4f < 1
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d8_w0_1_ok (by omega) hwm_0 hd4
                                                      · 
                                                        by_cases hwm_1 : w4f < 2
                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d8_w1_2_ok (by omega) hwm_1 hd4
                                                        · 
                                                          by_cases hwm_2 : w4f < 3
                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d8_w2_3_ok (by omega) hwm_2 hd4
                                                          · 
                                                            by_cases hwm_3 : w4f < 4
                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d8_w3_4_ok (by omega) hwm_3 hd4
                                                            · 
                                                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d8_w4_5_ok (by omega) hw4 hd4
                                                    · 
                                                      by_cases hdm_5 : dmask < 10
                                                      · have hdmeq : dmask = 9 := by simp at hhm hdm hw4 hd4; omega
                                                        subst hdmeq
                                                        by_cases hwm_0 : w4f < 1
                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d9_w0_1_ok (by omega) hwm_0 hd4
                                                        · 
                                                          by_cases hwm_1 : w4f < 2
                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d9_w1_2_ok (by omega) hwm_1 hd4
                                                          · 
                                                            by_cases hwm_2 : w4f < 3
                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d9_w2_3_ok (by omega) hwm_2 hd4
                                                            · 
                                                              by_cases hwm_3 : w4f < 4
                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d9_w3_4_ok (by omega) hwm_3 hd4
                                                              · 
                                                                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d9_w4_5_ok (by omega) hw4 hd4
                                                      · 
                                                        by_cases hdm_6 : dmask < 12
                                                        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h29_d10_12_ok (by omega) hdm_6 hsub hw4 hd4
                                                        · 
                                                          by_cases hdm_7 : dmask < 13
                                                          · have hdmeq : dmask = 12 := by simp at hhm hdm hw4 hd4; omega
                                                            subst hdmeq
                                                            by_cases hwm_0 : w4f < 1
                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d12_w0_1_ok (by omega) hwm_0 hd4
                                                            · 
                                                              by_cases hwm_1 : w4f < 2
                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d12_w1_2_ok (by omega) hwm_1 hd4
                                                              · 
                                                                by_cases hwm_2 : w4f < 3
                                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d12_w2_3_ok (by omega) hwm_2 hd4
                                                                · 
                                                                  by_cases hwm_3 : w4f < 4
                                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d12_w3_4_ok (by omega) hwm_3 hd4
                                                                  · 
                                                                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d12_w4_5_ok (by omega) hw4 hd4
                                                          · 
                                                            by_cases hdm_8 : dmask < 14
                                                            · have hdmeq : dmask = 13 := by simp at hhm hdm hw4 hd4; omega
                                                              subst hdmeq
                                                              by_cases hwm_0 : w4f < 1
                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d13_w0_1_ok (by omega) hwm_0 hd4
                                                              · 
                                                                by_cases hwm_1 : w4f < 2
                                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d13_w1_2_ok (by omega) hwm_1 hd4
                                                                · 
                                                                  by_cases hwm_2 : w4f < 3
                                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d13_w2_3_ok (by omega) hwm_2 hd4
                                                                  · 
                                                                    by_cases hwm_3 : w4f < 4
                                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d13_w3_4_ok (by omega) hwm_3 hd4
                                                                    · 
                                                                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d13_w4_5_ok (by omega) hw4 hd4
                                                            · 
                                                              by_cases hdm_9 : dmask < 20
                                                              · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h29_d14_20_ok (by omega) hdm_9 hsub hw4 hd4
                                                              · 
                                                                by_cases hdm_10 : dmask < 21
                                                                · have hdmeq : dmask = 20 := by simp at hhm hdm hw4 hd4; omega
                                                                  subst hdmeq
                                                                  by_cases hwm_0 : w4f < 1
                                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d20_w0_1_ok (by omega) hwm_0 hd4
                                                                  · 
                                                                    by_cases hwm_1 : w4f < 2
                                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d20_w1_2_ok (by omega) hwm_1 hd4
                                                                    · 
                                                                      by_cases hwm_2 : w4f < 3
                                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d20_w2_3_ok (by omega) hwm_2 hd4
                                                                      · 
                                                                        by_cases hwm_3 : w4f < 4
                                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d20_w3_4_ok (by omega) hwm_3 hd4
                                                                        · 
                                                                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d20_w4_5_ok (by omega) hw4 hd4
                                                                · 
                                                                  by_cases hdm_11 : dmask < 22
                                                                  · have hdmeq : dmask = 21 := by simp at hhm hdm hw4 hd4; omega
                                                                    subst hdmeq
                                                                    by_cases hwm_0 : w4f < 1
                                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d21_w0_1_ok (by omega) hwm_0 hd4
                                                                    · 
                                                                      by_cases hwm_1 : w4f < 2
                                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d21_w1_2_ok (by omega) hwm_1 hd4
                                                                      · 
                                                                        by_cases hwm_2 : w4f < 3
                                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d21_w2_3_ok (by omega) hwm_2 hd4
                                                                        · 
                                                                          by_cases hwm_3 : w4f < 4
                                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d21_w3_4_ok (by omega) hwm_3 hd4
                                                                          · 
                                                                            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d21_w4_5_ok (by omega) hw4 hd4
                                                                  · 
                                                                    by_cases hdm_12 : dmask < 24
                                                                    · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h29_d22_24_ok (by omega) hdm_12 hsub hw4 hd4
                                                                    · 
                                                                      by_cases hdm_13 : dmask < 25
                                                                      · have hdmeq : dmask = 24 := by simp at hhm hdm hw4 hd4; omega
                                                                        subst hdmeq
                                                                        by_cases hwm_0 : w4f < 1
                                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d24_w0_1_ok (by omega) hwm_0 hd4
                                                                        · 
                                                                          by_cases hwm_1 : w4f < 2
                                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d24_w1_2_ok (by omega) hwm_1 hd4
                                                                          · 
                                                                            by_cases hwm_2 : w4f < 3
                                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d24_w2_3_ok (by omega) hwm_2 hd4
                                                                            · 
                                                                              by_cases hwm_3 : w4f < 4
                                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d24_w3_4_ok (by omega) hwm_3 hd4
                                                                              · 
                                                                                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d24_w4_5_ok (by omega) hw4 hd4
                                                                      · 
                                                                        by_cases hdm_14 : dmask < 26
                                                                        · have hdmeq : dmask = 25 := by simp at hhm hdm hw4 hd4; omega
                                                                          subst hdmeq
                                                                          by_cases hwm_0 : w4f < 1
                                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d25_w0_1_ok (by omega) hwm_0 hd4
                                                                          · 
                                                                            by_cases hwm_1 : w4f < 2
                                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d25_w1_2_ok (by omega) hwm_1 hd4
                                                                            · 
                                                                              by_cases hwm_2 : w4f < 3
                                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d25_w2_3_ok (by omega) hwm_2 hd4
                                                                              · 
                                                                                by_cases hwm_3 : w4f < 4
                                                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d25_w3_4_ok (by omega) hwm_3 hd4
                                                                                · 
                                                                                  exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d25_w4_5_ok (by omega) hw4 hd4
                                                                        · 
                                                                          by_cases hdm_15 : dmask < 28
                                                                          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h29_d26_28_ok (by omega) hdm_15 hsub hw4 hd4
                                                                          · 
                                                                            by_cases hdm_16 : dmask < 29
                                                                            · have hdmeq : dmask = 28 := by simp at hhm hdm hw4 hd4; omega
                                                                              subst hdmeq
                                                                              by_cases hwm_0 : w4f < 1
                                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d28_w0_1_ok (by omega) hwm_0 hd4
                                                                              · 
                                                                                by_cases hwm_1 : w4f < 2
                                                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d28_w1_2_ok (by omega) hwm_1 hd4
                                                                                · 
                                                                                  by_cases hwm_2 : w4f < 3
                                                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d28_w2_3_ok (by omega) hwm_2 hd4
                                                                                  · 
                                                                                    by_cases hwm_3 : w4f < 4
                                                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d28_w3_4_ok (by omega) hwm_3 hd4
                                                                                    · 
                                                                                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d28_w4_5_ok (by omega) hw4 hd4
                                                                            · 
                                                                              by_cases hdm_17 : dmask < 30
                                                                              · have hdmeq : dmask = 29 := by simp at hhm hdm hw4 hd4; omega
                                                                                subst hdmeq
                                                                                by_cases hwm_0 : w4f < 1
                                                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d29_w0_1_ok (by omega) hwm_0 hd4
                                                                                · 
                                                                                  by_cases hwm_1 : w4f < 2
                                                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d29_w1_2_ok (by omega) hwm_1 hd4
                                                                                  · 
                                                                                    by_cases hwm_2 : w4f < 3
                                                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d29_w2_3_ok (by omega) hwm_2 hd4
                                                                                    · 
                                                                                      by_cases hwm_3 : w4f < 4
                                                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d29_w3_4_ok (by omega) hwm_3 hd4
                                                                                      · 
                                                                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h29_d29_w4_5_ok (by omega) hw4 hd4
                                                                              · 
                                                                                exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h29_d30_32_ok (by omega) hdm hsub hw4 hd4
                                          · 
                                            by_cases hhm_20 : hmask < 31
                                            · have hhmeq : hmask = 30 := by simp at hhm hdm hw4 hd4; omega
                                              subst hhmeq
                                              by_cases hdm_0 : dmask < 4
                                              · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h30_d0_4_ok (by omega) hdm_0 hsub hw4 hd4
                                              · 
                                                by_cases hdm_1 : dmask < 5
                                                · have hdmeq : dmask = 4 := by simp at hhm hdm hw4 hd4; omega
                                                  subst hdmeq
                                                  by_cases hwm_0 : w4f < 1
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d4_w0_1_ok (by omega) hwm_0 hd4
                                                  · 
                                                    by_cases hwm_1 : w4f < 2
                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d4_w1_2_ok (by omega) hwm_1 hd4
                                                    · 
                                                      by_cases hwm_2 : w4f < 3
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d4_w2_3_ok (by omega) hwm_2 hd4
                                                      · 
                                                        by_cases hwm_3 : w4f < 4
                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d4_w3_4_ok (by omega) hwm_3 hd4
                                                        · 
                                                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d4_w4_5_ok (by omega) hw4 hd4
                                                · 
                                                  by_cases hdm_2 : dmask < 6
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h30_d5_6_ok (by omega) hdm_2 hsub hw4 hd4
                                                  · 
                                                    by_cases hdm_3 : dmask < 7
                                                    · have hdmeq : dmask = 6 := by simp at hhm hdm hw4 hd4; omega
                                                      subst hdmeq
                                                      by_cases hwm_0 : w4f < 1
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d6_w0_1_ok (by omega) hwm_0 hd4
                                                      · 
                                                        by_cases hwm_1 : w4f < 2
                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d6_w1_2_ok (by omega) hwm_1 hd4
                                                        · 
                                                          by_cases hwm_2 : w4f < 3
                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d6_w2_3_ok (by omega) hwm_2 hd4
                                                          · 
                                                            by_cases hwm_3 : w4f < 4
                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d6_w3_4_ok (by omega) hwm_3 hd4
                                                            · 
                                                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d6_w4_5_ok (by omega) hw4 hd4
                                                    · 
                                                      by_cases hdm_4 : dmask < 8
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h30_d7_8_ok (by omega) hdm_4 hsub hw4 hd4
                                                      · 
                                                        by_cases hdm_5 : dmask < 9
                                                        · have hdmeq : dmask = 8 := by simp at hhm hdm hw4 hd4; omega
                                                          subst hdmeq
                                                          by_cases hwm_0 : w4f < 1
                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d8_w0_1_ok (by omega) hwm_0 hd4
                                                          · 
                                                            by_cases hwm_1 : w4f < 2
                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d8_w1_2_ok (by omega) hwm_1 hd4
                                                            · 
                                                              by_cases hwm_2 : w4f < 3
                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d8_w2_3_ok (by omega) hwm_2 hd4
                                                              · 
                                                                by_cases hwm_3 : w4f < 4
                                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d8_w3_4_ok (by omega) hwm_3 hd4
                                                                · 
                                                                  exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d8_w4_5_ok (by omega) hw4 hd4
                                                        · 
                                                          by_cases hdm_6 : dmask < 10
                                                          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h30_d9_10_ok (by omega) hdm_6 hsub hw4 hd4
                                                          · 
                                                            by_cases hdm_7 : dmask < 11
                                                            · have hdmeq : dmask = 10 := by simp at hhm hdm hw4 hd4; omega
                                                              subst hdmeq
                                                              by_cases hwm_0 : w4f < 1
                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d10_w0_1_ok (by omega) hwm_0 hd4
                                                              · 
                                                                by_cases hwm_1 : w4f < 2
                                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d10_w1_2_ok (by omega) hwm_1 hd4
                                                                · 
                                                                  by_cases hwm_2 : w4f < 3
                                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d10_w2_3_ok (by omega) hwm_2 hd4
                                                                  · 
                                                                    by_cases hwm_3 : w4f < 4
                                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d10_w3_4_ok (by omega) hwm_3 hd4
                                                                    · 
                                                                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d10_w4_5_ok (by omega) hw4 hd4
                                                            · 
                                                              by_cases hdm_8 : dmask < 12
                                                              · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h30_d11_12_ok (by omega) hdm_8 hsub hw4 hd4
                                                              · 
                                                                by_cases hdm_9 : dmask < 13
                                                                · have hdmeq : dmask = 12 := by simp at hhm hdm hw4 hd4; omega
                                                                  subst hdmeq
                                                                  by_cases hwm_0 : w4f < 1
                                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d12_w0_1_ok (by omega) hwm_0 hd4
                                                                  · 
                                                                    by_cases hwm_1 : w4f < 2
                                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d12_w1_2_ok (by omega) hwm_1 hd4
                                                                    · 
                                                                      by_cases hwm_2 : w4f < 3
                                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d12_w2_3_ok (by omega) hwm_2 hd4
                                                                      · 
                                                                        by_cases hwm_3 : w4f < 4
                                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d12_w3_4_ok (by omega) hwm_3 hd4
                                                                        · 
                                                                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d12_w4_5_ok (by omega) hw4 hd4
                                                                · 
                                                                  by_cases hdm_10 : dmask < 14
                                                                  · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h30_d13_14_ok (by omega) hdm_10 hsub hw4 hd4
                                                                  · 
                                                                    by_cases hdm_11 : dmask < 15
                                                                    · have hdmeq : dmask = 14 := by simp at hhm hdm hw4 hd4; omega
                                                                      subst hdmeq
                                                                      by_cases hwm_0 : w4f < 1
                                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d14_w0_1_ok (by omega) hwm_0 hd4
                                                                      · 
                                                                        by_cases hwm_1 : w4f < 2
                                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d14_w1_2_ok (by omega) hwm_1 hd4
                                                                        · 
                                                                          by_cases hwm_2 : w4f < 3
                                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d14_w2_3_ok (by omega) hwm_2 hd4
                                                                          · 
                                                                            by_cases hwm_3 : w4f < 4
                                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d14_w3_4_ok (by omega) hwm_3 hd4
                                                                            · 
                                                                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d14_w4_5_ok (by omega) hw4 hd4
                                                                    · 
                                                                      by_cases hdm_12 : dmask < 22
                                                                      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h30_d15_22_ok (by omega) hdm_12 hsub hw4 hd4
                                                                      · 
                                                                        by_cases hdm_13 : dmask < 23
                                                                        · have hdmeq : dmask = 22 := by simp at hhm hdm hw4 hd4; omega
                                                                          subst hdmeq
                                                                          by_cases hwm_0 : w4f < 1
                                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d22_w0_1_ok (by omega) hwm_0 hd4
                                                                          · 
                                                                            by_cases hwm_1 : w4f < 2
                                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d22_w1_2_ok (by omega) hwm_1 hd4
                                                                            · 
                                                                              by_cases hwm_2 : w4f < 3
                                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d22_w2_3_ok (by omega) hwm_2 hd4
                                                                              · 
                                                                                by_cases hwm_3 : w4f < 4
                                                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d22_w3_4_ok (by omega) hwm_3 hd4
                                                                                · 
                                                                                  exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d22_w4_5_ok (by omega) hw4 hd4
                                                                        · 
                                                                          by_cases hdm_14 : dmask < 26
                                                                          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h30_d23_26_ok (by omega) hdm_14 hsub hw4 hd4
                                                                          · 
                                                                            by_cases hdm_15 : dmask < 27
                                                                            · have hdmeq : dmask = 26 := by simp at hhm hdm hw4 hd4; omega
                                                                              subst hdmeq
                                                                              by_cases hwm_0 : w4f < 1
                                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d26_w0_1_ok (by omega) hwm_0 hd4
                                                                              · 
                                                                                by_cases hwm_1 : w4f < 2
                                                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d26_w1_2_ok (by omega) hwm_1 hd4
                                                                                · 
                                                                                  by_cases hwm_2 : w4f < 3
                                                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d26_w2_3_ok (by omega) hwm_2 hd4
                                                                                  · 
                                                                                    by_cases hwm_3 : w4f < 4
                                                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d26_w3_4_ok (by omega) hwm_3 hd4
                                                                                    · 
                                                                                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d26_w4_5_ok (by omega) hw4 hd4
                                                                            · 
                                                                              by_cases hdm_16 : dmask < 28
                                                                              · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h30_d27_28_ok (by omega) hdm_16 hsub hw4 hd4
                                                                              · 
                                                                                by_cases hdm_17 : dmask < 29
                                                                                · have hdmeq : dmask = 28 := by simp at hhm hdm hw4 hd4; omega
                                                                                  subst hdmeq
                                                                                  by_cases hwm_0 : w4f < 1
                                                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d28_w0_1_ok (by omega) hwm_0 hd4
                                                                                  · 
                                                                                    by_cases hwm_1 : w4f < 2
                                                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d28_w1_2_ok (by omega) hwm_1 hd4
                                                                                    · 
                                                                                      by_cases hwm_2 : w4f < 3
                                                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d28_w2_3_ok (by omega) hwm_2 hd4
                                                                                      · 
                                                                                        by_cases hwm_3 : w4f < 4
                                                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d28_w3_4_ok (by omega) hwm_3 hd4
                                                                                        · 
                                                                                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d28_w4_5_ok (by omega) hw4 hd4
                                                                                · 
                                                                                  by_cases hdm_18 : dmask < 30
                                                                                  · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h30_d29_30_ok (by omega) hdm_18 hsub hw4 hd4
                                                                                  · 
                                                                                    by_cases hdm_19 : dmask < 31
                                                                                    · have hdmeq : dmask = 30 := by simp at hhm hdm hw4 hd4; omega
                                                                                      subst hdmeq
                                                                                      by_cases hwm_0 : w4f < 1
                                                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d30_w0_1_ok (by omega) hwm_0 hd4
                                                                                      · 
                                                                                        by_cases hwm_1 : w4f < 2
                                                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d30_w1_2_ok (by omega) hwm_1 hd4
                                                                                        · 
                                                                                          by_cases hwm_2 : w4f < 3
                                                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d30_w2_3_ok (by omega) hwm_2 hd4
                                                                                          · 
                                                                                            by_cases hwm_3 : w4f < 4
                                                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d30_w3_4_ok (by omega) hwm_3 hd4
                                                                                            · 
                                                                                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h30_d30_w4_5_ok (by omega) hw4 hd4
                                                                                    · 
                                                                                      exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h30_d31_32_ok (by omega) hdm hsub hw4 hd4
                                            · 
                                              have hhmeq : hmask = 31 := by simp at hhm hdm hw4 hd4; omega
                                              subst hhmeq
                                              by_cases hdm_0 : dmask < 1
                                              · have hdmeq : dmask = 0 := by simp at hhm hdm hw4 hd4; omega
                                                subst hdmeq
                                                by_cases hwm_0 : w4f < 1
                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d0_w0_1_ok (by omega) hwm_0 hd4
                                                · 
                                                  by_cases hwm_1 : w4f < 2
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d0_w1_2_ok (by omega) hwm_1 hd4
                                                  · 
                                                    by_cases hwm_2 : w4f < 3
                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d0_w2_3_ok (by omega) hwm_2 hd4
                                                    · 
                                                      by_cases hwm_3 : w4f < 4
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d0_w3_4_ok (by omega) hwm_3 hd4
                                                      · 
                                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d0_w4_5_ok (by omega) hw4 hd4
                                              · 
                                                by_cases hdm_1 : dmask < 2
                                                · have hdmeq : dmask = 1 := by simp at hhm hdm hw4 hd4; omega
                                                  subst hdmeq
                                                  by_cases hwm_0 : w4f < 1
                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d1_w0_1_ok (by omega) hwm_0 hd4
                                                  · 
                                                    by_cases hwm_1 : w4f < 2
                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d1_w1_2_ok (by omega) hwm_1 hd4
                                                    · 
                                                      by_cases hwm_2 : w4f < 3
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d1_w2_3_ok (by omega) hwm_2 hd4
                                                      · 
                                                        by_cases hwm_3 : w4f < 4
                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d1_w3_4_ok (by omega) hwm_3 hd4
                                                        · 
                                                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d1_w4_5_ok (by omega) hw4 hd4
                                                · 
                                                  by_cases hdm_2 : dmask < 3
                                                  · have hdmeq : dmask = 2 := by simp at hhm hdm hw4 hd4; omega
                                                    subst hdmeq
                                                    by_cases hwm_0 : w4f < 1
                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d2_w0_1_ok (by omega) hwm_0 hd4
                                                    · 
                                                      by_cases hwm_1 : w4f < 2
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d2_w1_2_ok (by omega) hwm_1 hd4
                                                      · 
                                                        by_cases hwm_2 : w4f < 3
                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d2_w2_3_ok (by omega) hwm_2 hd4
                                                        · 
                                                          by_cases hwm_3 : w4f < 4
                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d2_w3_4_ok (by omega) hwm_3 hd4
                                                          · 
                                                            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d2_w4_5_ok (by omega) hw4 hd4
                                                  · 
                                                    by_cases hdm_3 : dmask < 4
                                                    · have hdmeq : dmask = 3 := by simp at hhm hdm hw4 hd4; omega
                                                      subst hdmeq
                                                      by_cases hwm_0 : w4f < 1
                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d3_w0_1_ok (by omega) hwm_0 hd4
                                                      · 
                                                        by_cases hwm_1 : w4f < 2
                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d3_w1_2_ok (by omega) hwm_1 hd4
                                                        · 
                                                          by_cases hwm_2 : w4f < 3
                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d3_w2_3_ok (by omega) hwm_2 hd4
                                                          · 
                                                            by_cases hwm_3 : w4f < 4
                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d3_w3_4_ok (by omega) hwm_3 hd4
                                                            · 
                                                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d3_w4_5_ok (by omega) hw4 hd4
                                                    · 
                                                      by_cases hdm_4 : dmask < 5
                                                      · have hdmeq : dmask = 4 := by simp at hhm hdm hw4 hd4; omega
                                                        subst hdmeq
                                                        by_cases hwm_0 : w4f < 1
                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d4_w0_1_ok (by omega) hwm_0 hd4
                                                        · 
                                                          by_cases hwm_1 : w4f < 2
                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d4_w1_2_ok (by omega) hwm_1 hd4
                                                          · 
                                                            by_cases hwm_2 : w4f < 3
                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d4_w2_3_ok (by omega) hwm_2 hd4
                                                            · 
                                                              by_cases hwm_3 : w4f < 4
                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d4_w3_4_ok (by omega) hwm_3 hd4
                                                              · 
                                                                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d4_w4_5_ok (by omega) hw4 hd4
                                                      · 
                                                        by_cases hdm_5 : dmask < 6
                                                        · have hdmeq : dmask = 5 := by simp at hhm hdm hw4 hd4; omega
                                                          subst hdmeq
                                                          by_cases hwm_0 : w4f < 1
                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d5_w0_1_ok (by omega) hwm_0 hd4
                                                          · 
                                                            by_cases hwm_1 : w4f < 2
                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d5_w1_2_ok (by omega) hwm_1 hd4
                                                            · 
                                                              by_cases hwm_2 : w4f < 3
                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d5_w2_3_ok (by omega) hwm_2 hd4
                                                              · 
                                                                by_cases hwm_3 : w4f < 4
                                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d5_w3_4_ok (by omega) hwm_3 hd4
                                                                · 
                                                                  exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d5_w4_5_ok (by omega) hw4 hd4
                                                        · 
                                                          by_cases hdm_6 : dmask < 7
                                                          · have hdmeq : dmask = 6 := by simp at hhm hdm hw4 hd4; omega
                                                            subst hdmeq
                                                            by_cases hwm_0 : w4f < 1
                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d6_w0_1_ok (by omega) hwm_0 hd4
                                                            · 
                                                              by_cases hwm_1 : w4f < 2
                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d6_w1_2_ok (by omega) hwm_1 hd4
                                                              · 
                                                                by_cases hwm_2 : w4f < 3
                                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d6_w2_3_ok (by omega) hwm_2 hd4
                                                                · 
                                                                  by_cases hwm_3 : w4f < 4
                                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d6_w3_4_ok (by omega) hwm_3 hd4
                                                                  · 
                                                                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d6_w4_5_ok (by omega) hw4 hd4
                                                          · 
                                                            by_cases hdm_7 : dmask < 8
                                                            · have hdmeq : dmask = 7 := by simp at hhm hdm hw4 hd4; omega
                                                              subst hdmeq
                                                              by_cases hwm_0 : w4f < 1
                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d7_w0_1_ok (by omega) hwm_0 hd4
                                                              · 
                                                                by_cases hwm_1 : w4f < 2
                                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d7_w1_2_ok (by omega) hwm_1 hd4
                                                                · 
                                                                  by_cases hwm_2 : w4f < 3
                                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d7_w2_3_ok (by omega) hwm_2 hd4
                                                                  · 
                                                                    by_cases hwm_3 : w4f < 4
                                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d7_w3_4_ok (by omega) hwm_3 hd4
                                                                    · 
                                                                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d7_w4_5_ok (by omega) hw4 hd4
                                                            · 
                                                              by_cases hdm_8 : dmask < 9
                                                              · have hdmeq : dmask = 8 := by simp at hhm hdm hw4 hd4; omega
                                                                subst hdmeq
                                                                by_cases hwm_0 : w4f < 1
                                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d8_w0_1_ok (by omega) hwm_0 hd4
                                                                · 
                                                                  by_cases hwm_1 : w4f < 2
                                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d8_w1_2_ok (by omega) hwm_1 hd4
                                                                  · 
                                                                    by_cases hwm_2 : w4f < 3
                                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d8_w2_3_ok (by omega) hwm_2 hd4
                                                                    · 
                                                                      by_cases hwm_3 : w4f < 4
                                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d8_w3_4_ok (by omega) hwm_3 hd4
                                                                      · 
                                                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d8_w4_5_ok (by omega) hw4 hd4
                                                              · 
                                                                by_cases hdm_9 : dmask < 10
                                                                · have hdmeq : dmask = 9 := by simp at hhm hdm hw4 hd4; omega
                                                                  subst hdmeq
                                                                  by_cases hwm_0 : w4f < 1
                                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d9_w0_1_ok (by omega) hwm_0 hd4
                                                                  · 
                                                                    by_cases hwm_1 : w4f < 2
                                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d9_w1_2_ok (by omega) hwm_1 hd4
                                                                    · 
                                                                      by_cases hwm_2 : w4f < 3
                                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d9_w2_3_ok (by omega) hwm_2 hd4
                                                                      · 
                                                                        by_cases hwm_3 : w4f < 4
                                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d9_w3_4_ok (by omega) hwm_3 hd4
                                                                        · 
                                                                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d9_w4_5_ok (by omega) hw4 hd4
                                                                · 
                                                                  by_cases hdm_10 : dmask < 11
                                                                  · have hdmeq : dmask = 10 := by simp at hhm hdm hw4 hd4; omega
                                                                    subst hdmeq
                                                                    by_cases hwm_0 : w4f < 1
                                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d10_w0_1_ok (by omega) hwm_0 hd4
                                                                    · 
                                                                      by_cases hwm_1 : w4f < 2
                                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d10_w1_2_ok (by omega) hwm_1 hd4
                                                                      · 
                                                                        by_cases hwm_2 : w4f < 3
                                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d10_w2_3_ok (by omega) hwm_2 hd4
                                                                        · 
                                                                          by_cases hwm_3 : w4f < 4
                                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d10_w3_4_ok (by omega) hwm_3 hd4
                                                                          · 
                                                                            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d10_w4_5_ok (by omega) hw4 hd4
                                                                  · 
                                                                    by_cases hdm_11 : dmask < 12
                                                                    · have hdmeq : dmask = 11 := by simp at hhm hdm hw4 hd4; omega
                                                                      subst hdmeq
                                                                      by_cases hwm_0 : w4f < 1
                                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d11_w0_1_ok (by omega) hwm_0 hd4
                                                                      · 
                                                                        by_cases hwm_1 : w4f < 2
                                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d11_w1_2_ok (by omega) hwm_1 hd4
                                                                        · 
                                                                          by_cases hwm_2 : w4f < 3
                                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d11_w2_3_ok (by omega) hwm_2 hd4
                                                                          · 
                                                                            by_cases hwm_3 : w4f < 4
                                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d11_w3_4_ok (by omega) hwm_3 hd4
                                                                            · 
                                                                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d11_w4_5_ok (by omega) hw4 hd4
                                                                    · 
                                                                      by_cases hdm_12 : dmask < 13
                                                                      · have hdmeq : dmask = 12 := by simp at hhm hdm hw4 hd4; omega
                                                                        subst hdmeq
                                                                        by_cases hwm_0 : w4f < 1
                                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d12_w0_1_ok (by omega) hwm_0 hd4
                                                                        · 
                                                                          by_cases hwm_1 : w4f < 2
                                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d12_w1_2_ok (by omega) hwm_1 hd4
                                                                          · 
                                                                            by_cases hwm_2 : w4f < 3
                                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d12_w2_3_ok (by omega) hwm_2 hd4
                                                                            · 
                                                                              by_cases hwm_3 : w4f < 4
                                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d12_w3_4_ok (by omega) hwm_3 hd4
                                                                              · 
                                                                                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d12_w4_5_ok (by omega) hw4 hd4
                                                                      · 
                                                                        by_cases hdm_13 : dmask < 14
                                                                        · have hdmeq : dmask = 13 := by simp at hhm hdm hw4 hd4; omega
                                                                          subst hdmeq
                                                                          by_cases hwm_0 : w4f < 1
                                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d13_w0_1_ok (by omega) hwm_0 hd4
                                                                          · 
                                                                            by_cases hwm_1 : w4f < 2
                                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d13_w1_2_ok (by omega) hwm_1 hd4
                                                                            · 
                                                                              by_cases hwm_2 : w4f < 3
                                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d13_w2_3_ok (by omega) hwm_2 hd4
                                                                              · 
                                                                                by_cases hwm_3 : w4f < 4
                                                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d13_w3_4_ok (by omega) hwm_3 hd4
                                                                                · 
                                                                                  exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d13_w4_5_ok (by omega) hw4 hd4
                                                                        · 
                                                                          by_cases hdm_14 : dmask < 15
                                                                          · have hdmeq : dmask = 14 := by simp at hhm hdm hw4 hd4; omega
                                                                            subst hdmeq
                                                                            by_cases hwm_0 : w4f < 1
                                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d14_w0_1_ok (by omega) hwm_0 hd4
                                                                            · 
                                                                              by_cases hwm_1 : w4f < 2
                                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d14_w1_2_ok (by omega) hwm_1 hd4
                                                                              · 
                                                                                by_cases hwm_2 : w4f < 3
                                                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d14_w2_3_ok (by omega) hwm_2 hd4
                                                                                · 
                                                                                  by_cases hwm_3 : w4f < 4
                                                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d14_w3_4_ok (by omega) hwm_3 hd4
                                                                                  · 
                                                                                    exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d14_w4_5_ok (by omega) hw4 hd4
                                                                          · 
                                                                            by_cases hdm_15 : dmask < 16
                                                                            · have hdmeq : dmask = 15 := by simp at hhm hdm hw4 hd4; omega
                                                                              subst hdmeq
                                                                              by_cases hwm_0 : w4f < 1
                                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d15_w0_1_ok (by omega) hwm_0 hd4
                                                                              · 
                                                                                by_cases hwm_1 : w4f < 2
                                                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d15_w1_2_ok (by omega) hwm_1 hd4
                                                                                · 
                                                                                  by_cases hwm_2 : w4f < 3
                                                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d15_w2_3_ok (by omega) hwm_2 hd4
                                                                                  · 
                                                                                    by_cases hwm_3 : w4f < 4
                                                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d15_w3_4_ok (by omega) hwm_3 hd4
                                                                                    · 
                                                                                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d15_w4_5_ok (by omega) hw4 hd4
                                                                            · 
                                                                              by_cases hdm_16 : dmask < 19
                                                                              · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h31_d16_19_ok (by omega) hdm_16 hsub hw4 hd4
                                                                              · 
                                                                                by_cases hdm_17 : dmask < 20
                                                                                · have hdmeq : dmask = 19 := by simp at hhm hdm hw4 hd4; omega
                                                                                  subst hdmeq
                                                                                  by_cases hwm_0 : w4f < 1
                                                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d19_w0_1_ok (by omega) hwm_0 hd4
                                                                                  · 
                                                                                    by_cases hwm_1 : w4f < 2
                                                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d19_w1_2_ok (by omega) hwm_1 hd4
                                                                                    · 
                                                                                      by_cases hwm_2 : w4f < 3
                                                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d19_w2_3_ok (by omega) hwm_2 hd4
                                                                                      · 
                                                                                        by_cases hwm_3 : w4f < 4
                                                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d19_w3_4_ok (by omega) hwm_3 hd4
                                                                                        · 
                                                                                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d19_w4_5_ok (by omega) hw4 hd4
                                                                                · 
                                                                                  by_cases hdm_18 : dmask < 21
                                                                                  · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h31_d20_21_ok (by omega) hdm_18 hsub hw4 hd4
                                                                                  · 
                                                                                    by_cases hdm_19 : dmask < 22
                                                                                    · have hdmeq : dmask = 21 := by simp at hhm hdm hw4 hd4; omega
                                                                                      subst hdmeq
                                                                                      by_cases hwm_0 : w4f < 1
                                                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d21_w0_1_ok (by omega) hwm_0 hd4
                                                                                      · 
                                                                                        by_cases hwm_1 : w4f < 2
                                                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d21_w1_2_ok (by omega) hwm_1 hd4
                                                                                        · 
                                                                                          by_cases hwm_2 : w4f < 3
                                                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d21_w2_3_ok (by omega) hwm_2 hd4
                                                                                          · 
                                                                                            by_cases hwm_3 : w4f < 4
                                                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d21_w3_4_ok (by omega) hwm_3 hd4
                                                                                            · 
                                                                                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d21_w4_5_ok (by omega) hw4 hd4
                                                                                    · 
                                                                                      by_cases hdm_20 : dmask < 23
                                                                                      · have hdmeq : dmask = 22 := by simp at hhm hdm hw4 hd4; omega
                                                                                        subst hdmeq
                                                                                        by_cases hwm_0 : w4f < 1
                                                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d22_w0_1_ok (by omega) hwm_0 hd4
                                                                                        · 
                                                                                          by_cases hwm_1 : w4f < 2
                                                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d22_w1_2_ok (by omega) hwm_1 hd4
                                                                                          · 
                                                                                            by_cases hwm_2 : w4f < 3
                                                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d22_w2_3_ok (by omega) hwm_2 hd4
                                                                                            · 
                                                                                              by_cases hwm_3 : w4f < 4
                                                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d22_w3_4_ok (by omega) hwm_3 hd4
                                                                                              · 
                                                                                                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d22_w4_5_ok (by omega) hw4 hd4
                                                                                      · 
                                                                                        by_cases hdm_21 : dmask < 24
                                                                                        · have hdmeq : dmask = 23 := by simp at hhm hdm hw4 hd4; omega
                                                                                          subst hdmeq
                                                                                          by_cases hwm_0 : w4f < 1
                                                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d23_w0_1_ok (by omega) hwm_0 hd4
                                                                                          · 
                                                                                            by_cases hwm_1 : w4f < 2
                                                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d23_w1_2_ok (by omega) hwm_1 hd4
                                                                                            · 
                                                                                              by_cases hwm_2 : w4f < 3
                                                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d23_w2_3_ok (by omega) hwm_2 hd4
                                                                                              · 
                                                                                                by_cases hwm_3 : w4f < 4
                                                                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d23_w3_4_ok (by omega) hwm_3 hd4
                                                                                                · 
                                                                                                  exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d23_w4_5_ok (by omega) hw4 hd4
                                                                                        · 
                                                                                          by_cases hdm_22 : dmask < 25
                                                                                          · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h31_d24_25_ok (by omega) hdm_22 hsub hw4 hd4
                                                                                          · 
                                                                                            by_cases hdm_23 : dmask < 26
                                                                                            · have hdmeq : dmask = 25 := by simp at hhm hdm hw4 hd4; omega
                                                                                              subst hdmeq
                                                                                              by_cases hwm_0 : w4f < 1
                                                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d25_w0_1_ok (by omega) hwm_0 hd4
                                                                                              · 
                                                                                                by_cases hwm_1 : w4f < 2
                                                                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d25_w1_2_ok (by omega) hwm_1 hd4
                                                                                                · 
                                                                                                  by_cases hwm_2 : w4f < 3
                                                                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d25_w2_3_ok (by omega) hwm_2 hd4
                                                                                                  · 
                                                                                                    by_cases hwm_3 : w4f < 4
                                                                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d25_w3_4_ok (by omega) hwm_3 hd4
                                                                                                    · 
                                                                                                      exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d25_w4_5_ok (by omega) hw4 hd4
                                                                                            · 
                                                                                              by_cases hdm_24 : dmask < 27
                                                                                              · have hdmeq : dmask = 26 := by simp at hhm hdm hw4 hd4; omega
                                                                                                subst hdmeq
                                                                                                by_cases hwm_0 : w4f < 1
                                                                                                · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d26_w0_1_ok (by omega) hwm_0 hd4
                                                                                                · 
                                                                                                  by_cases hwm_1 : w4f < 2
                                                                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d26_w1_2_ok (by omega) hwm_1 hd4
                                                                                                  · 
                                                                                                    by_cases hwm_2 : w4f < 3
                                                                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d26_w2_3_ok (by omega) hwm_2 hd4
                                                                                                    · 
                                                                                                      by_cases hwm_3 : w4f < 4
                                                                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d26_w3_4_ok (by omega) hwm_3 hd4
                                                                                                      · 
                                                                                                        exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d26_w4_5_ok (by omega) hw4 hd4
                                                                                              · 
                                                                                                by_cases hdm_25 : dmask < 28
                                                                                                · have hdmeq : dmask = 27 := by simp at hhm hdm hw4 hd4; omega
                                                                                                  subst hdmeq
                                                                                                  by_cases hwm_0 : w4f < 1
                                                                                                  · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d27_w0_1_ok (by omega) hwm_0 hd4
                                                                                                  · 
                                                                                                    by_cases hwm_1 : w4f < 2
                                                                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d27_w1_2_ok (by omega) hwm_1 hd4
                                                                                                    · 
                                                                                                      by_cases hwm_2 : w4f < 3
                                                                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d27_w2_3_ok (by omega) hwm_2 hd4
                                                                                                      · 
                                                                                                        by_cases hwm_3 : w4f < 4
                                                                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d27_w3_4_ok (by omega) hwm_3 hd4
                                                                                                        · 
                                                                                                          exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d27_w4_5_ok (by omega) hw4 hd4
                                                                                                · 
                                                                                                  by_cases hdm_26 : dmask < 29
                                                                                                  · have hdmeq : dmask = 28 := by simp at hhm hdm hw4 hd4; omega
                                                                                                    subst hdmeq
                                                                                                    by_cases hwm_0 : w4f < 1
                                                                                                    · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d28_w0_1_ok (by omega) hwm_0 hd4
                                                                                                    · 
                                                                                                      by_cases hwm_1 : w4f < 2
                                                                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d28_w1_2_ok (by omega) hwm_1 hd4
                                                                                                      · 
                                                                                                        by_cases hwm_2 : w4f < 3
                                                                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d28_w2_3_ok (by omega) hwm_2 hd4
                                                                                                        · 
                                                                                                          by_cases hwm_3 : w4f < 4
                                                                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d28_w3_4_ok (by omega) hwm_3 hd4
                                                                                                          · 
                                                                                                            exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d28_w4_5_ok (by omega) hw4 hd4
                                                                                                  · 
                                                                                                    by_cases hdm_27 : dmask < 30
                                                                                                    · have hdmeq : dmask = 29 := by simp at hhm hdm hw4 hd4; omega
                                                                                                      subst hdmeq
                                                                                                      by_cases hwm_0 : w4f < 1
                                                                                                      · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d29_w0_1_ok (by omega) hwm_0 hd4
                                                                                                      · 
                                                                                                        by_cases hwm_1 : w4f < 2
                                                                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d29_w1_2_ok (by omega) hwm_1 hd4
                                                                                                        · 
                                                                                                          by_cases hwm_2 : w4f < 3
                                                                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d29_w2_3_ok (by omega) hwm_2 hd4
                                                                                                          · 
                                                                                                            by_cases hwm_3 : w4f < 4
                                                                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d29_w3_4_ok (by omega) hwm_3 hd4
                                                                                                            · 
                                                                                                              exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d29_w4_5_ok (by omega) hw4 hd4
                                                                                                    · 
                                                                                                      by_cases hdm_28 : dmask < 31
                                                                                                      · have hdmeq : dmask = 30 := by simp at hhm hdm hw4 hd4; omega
                                                                                                        subst hdmeq
                                                                                                        by_cases hwm_0 : w4f < 1
                                                                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d30_w0_1_ok (by omega) hwm_0 hd4
                                                                                                        · 
                                                                                                          by_cases hwm_1 : w4f < 2
                                                                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d30_w1_2_ok (by omega) hwm_1 hd4
                                                                                                          · 
                                                                                                            by_cases hwm_2 : w4f < 3
                                                                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d30_w2_3_ok (by omega) hwm_2 hd4
                                                                                                            · 
                                                                                                              by_cases hwm_3 : w4f < 4
                                                                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d30_w3_4_ok (by omega) hwm_3 hd4
                                                                                                              · 
                                                                                                                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d30_w4_5_ok (by omega) hw4 hd4
                                                                                                      · 
                                                                                                        have hdmeq : dmask = 31 := by simp at hhm hdm hw4 hd4; omega
                                                                                                        subst hdmeq
                                                                                                        by_cases hwm_0 : w4f < 1
                                                                                                        · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d31_w0_1_ok (by omega) hwm_0 hd4
                                                                                                        · 
                                                                                                          by_cases hwm_1 : w4f < 2
                                                                                                          · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d31_w1_2_ok (by omega) hwm_1 hd4
                                                                                                          · 
                                                                                                            by_cases hwm_2 : w4f < 3
                                                                                                            · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d31_w2_3_ok (by omega) hwm_2 hd4
                                                                                                            · 
                                                                                                              by_cases hwm_3 : w4f < 4
                                                                                                              · exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d31_w3_4_ok (by omega) hwm_3 hd4
                                                                                                              · 
                                                                                                                exact comboI2CertOk_of_checkPartI2CertRangeDW partI2_170_h31_d31_w4_5_ok (by omega) hw4 hd4
  cases hpart

end Koala6974.Band74M.RescueTables

end Band74M

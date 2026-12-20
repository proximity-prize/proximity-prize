import ProximityPrize.SubmissionLower.ScaledFund7039
import ProximityPrize.SubmissionLower.ScaledRange7039P6Refit7040RowsBundle000
import ProximityPrize.SubmissionLower.ScaledRange7039P6Refit7040RowsBundle001

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

theorem proof2031_9_1 : schedule 2031 2600 9 1 60 67700000000000000 ⟨14394686975671740,64833846240709627,689195723148977⟩ 88823838465307792 6 refitP6_1 90 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP6_1_checked2031_2600,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb5 : b ≤ 5
    · refine ⟨refitP6_2, 96, 1, 5, by omega, by omega, refitP6_2_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb6 : b ≤ 6
    · refine ⟨refitP6_3, 93, 6, 6, by omega, by omega, refitP6_3_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refitP6_4, 91, 7, 7, by omega, by omega, refitP6_4_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb10 : b ≤ 10
    · refine ⟨refitP6_5, 90, 8, 10, by omega, by omega, refitP6_5_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb14 : b ≤ 14
    · refine ⟨refitP6_6, 89, 11, 14, by omega, by omega, refitP6_6_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb23 : b ≤ 23
    · refine ⟨refitP6_7, 89, 15, 23, by omega, by omega, refitP6_7_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb35 : b ≤ 35
    · refine ⟨refitP6_8, 89, 24, 35, by omega, by omega, refitP6_8_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb50 : b ≤ 50
    · refine ⟨refitP6_9, 89, 36, 50, by omega, by omega, refitP6_9_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb55 : b ≤ 55
    · refine ⟨refitP6_10, 89, 51, 55, by omega, by omega, refitP6_10_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_11, 89, 56, 60, by omega, by omega, refitP6_11_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refitP6_1, 90, 1, 17, by omega, by omega, refitP6_1_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb55 : b ≤ 55
    · refine ⟨refitP6_12, 89, 18, 55, by omega, by omega, refitP6_12_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_8, 89, 56, 60, by omega, by omega, refitP6_8_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP6_13, 89, 1, 60, by omega, by omega, refitP6_13_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP6_14, 89, 1, 60, by omega, by omega, refitP6_14_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_61 : schedule 2031 2600 9 61 70 67700000000000000 ⟨14394686975671740,64557588264424752,728661148332530⟩ 88902769315674896 6 refitP6_1 90 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP6_1_checked2031_2600,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb5 : b ≤ 5
    · refine ⟨refitP6_2, 96, 1, 5, by omega, by omega, refitP6_2_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb6 : b ≤ 6
    · refine ⟨refitP6_3, 93, 6, 6, by omega, by omega, refitP6_3_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refitP6_4, 91, 7, 7, by omega, by omega, refitP6_4_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb10 : b ≤ 10
    · refine ⟨refitP6_5, 90, 8, 10, by omega, by omega, refitP6_5_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb15 : b ≤ 15
    · refine ⟨refitP6_6, 89, 11, 15, by omega, by omega, refitP6_6_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb23 : b ≤ 23
    · refine ⟨refitP6_7, 89, 16, 23, by omega, by omega, refitP6_7_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb36 : b ≤ 36
    · refine ⟨refitP6_8, 89, 24, 36, by omega, by omega, refitP6_8_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb52 : b ≤ 52
    · refine ⟨refitP6_9, 89, 37, 52, by omega, by omega, refitP6_9_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb56 : b ≤ 56
    · refine ⟨refitP6_10, 89, 53, 56, by omega, by omega, refitP6_10_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb61 : b ≤ 61
    · refine ⟨refitP6_11, 89, 57, 61, by omega, by omega, refitP6_11_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb63 : b ≤ 63
    · refine ⟨refitP6_15, 89, 62, 63, by omega, by omega, refitP6_15_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_16, 89, 64, 70, by omega, by omega, refitP6_16_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refitP6_1, 90, 1, 17, by omega, by omega, refitP6_1_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb55 : b ≤ 55
    · refine ⟨refitP6_12, 89, 18, 55, by omega, by omega, refitP6_12_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_8, 89, 56, 70, by omega, by omega, refitP6_8_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb62 : b ≤ 62
    · refine ⟨refitP6_13, 89, 1, 62, by omega, by omega, refitP6_13_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_12, 89, 63, 70, by omega, by omega, refitP6_12_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP6_17, 89, 1, 70, by omega, by omega, refitP6_17_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_71 : schedule 2031 2600 9 71 85 67700000000000000 ⟨14394686975671740,53038267971876703,911507502182499⟩ 60285114574540736 6 refitP6_18 90 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP6_18_checked2031_2600,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb3 : b ≤ 3
    · refine ⟨refitP6_2, 96, 1, 3, by omega, by omega, refitP6_2_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb6 : b ≤ 6
    · refine ⟨refitP6_19, 93, 4, 6, by omega, by omega, refitP6_19_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refitP6_18, 90, 7, 7, by omega, by omega, refitP6_18_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP6_20, 90, 8, 9, by omega, by omega, refitP6_20_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb13 : b ≤ 13
    · refine ⟨refitP6_6, 89, 10, 13, by omega, by omega, refitP6_6_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb20 : b ≤ 20
    · refine ⟨refitP6_21, 89, 14, 20, by omega, by omega, refitP6_21_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb25 : b ≤ 25
    · refine ⟨refitP6_12, 89, 21, 25, by omega, by omega, refitP6_12_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb34 : b ≤ 34
    · refine ⟨refitP6_22, 89, 26, 34, by omega, by omega, refitP6_22_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb50 : b ≤ 50
    · refine ⟨refitP6_9, 89, 35, 50, by omega, by omega, refitP6_9_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb55 : b ≤ 55
    · refine ⟨refitP6_10, 89, 51, 55, by omega, by omega, refitP6_10_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb61 : b ≤ 61
    · refine ⟨refitP6_11, 89, 56, 61, by omega, by omega, refitP6_11_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb63 : b ≤ 63
    · refine ⟨refitP6_15, 89, 62, 63, by omega, by omega, refitP6_15_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb80 : b ≤ 80
    · refine ⟨refitP6_16, 89, 64, 80, by omega, by omega, refitP6_16_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_23, 89, 81, 85, by omega, by omega, refitP6_23_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb14 : b ≤ 14
    · refine ⟨refitP6_18, 90, 1, 14, by omega, by omega, refitP6_18_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb41 : b ≤ 41
    · refine ⟨refitP6_7, 89, 15, 41, by omega, by omega, refitP6_7_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_9, 89, 42, 85, by omega, by omega, refitP6_9_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb53 : b ≤ 53
    · refine ⟨refitP6_13, 89, 1, 53, by omega, by omega, refitP6_13_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_8, 89, 54, 85, by omega, by omega, refitP6_8_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP6_24, 89, 1, 85, by omega, by omega, refitP6_24_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_86 : schedule 2031 2600 9 86 100 67700000000000000 ⟨14394686975671740,49628524958145528,1002292429227203⟩ 63422502807137800 6 refitP6_25 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP6_25_checked2031_2600,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb3 : b ≤ 3
    · refine ⟨refitP6_2, 96, 1, 3, by omega, by omega, refitP6_2_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb6 : b ≤ 6
    · refine ⟨refitP6_19, 93, 4, 6, by omega, by omega, refitP6_19_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refitP6_18, 90, 7, 7, by omega, by omega, refitP6_18_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP6_26, 89, 8, 9, by omega, by omega, refitP6_26_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb12 : b ≤ 12
    · refine ⟨refitP6_6, 89, 10, 12, by omega, by omega, refitP6_6_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb15 : b ≤ 15
    · refine ⟨refitP6_27, 89, 13, 15, by omega, by omega, refitP6_27_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb20 : b ≤ 20
    · refine ⟨refitP6_7, 89, 16, 20, by omega, by omega, refitP6_7_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb25 : b ≤ 25
    · refine ⟨refitP6_12, 89, 21, 25, by omega, by omega, refitP6_12_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb34 : b ≤ 34
    · refine ⟨refitP6_22, 89, 26, 34, by omega, by omega, refitP6_22_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb54 : b ≤ 54
    · refine ⟨refitP6_28, 89, 35, 54, by omega, by omega, refitP6_28_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb86 : b ≤ 86
    · refine ⟨refitP6_29, 89, 55, 86, by omega, by omega, refitP6_29_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb95 : b ≤ 95
    · refine ⟨refitP6_23, 89, 87, 95, by omega, by omega, refitP6_23_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb96 : b ≤ 96
    · refine ⟨refitP6_30, 89, 96, 96, by omega, by omega, refitP6_30_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_31, 89, 97, 100, by omega, by omega, refitP6_31_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb19 : b ≤ 19
    · refine ⟨refitP6_25, 89, 1, 19, by omega, by omega, refitP6_25_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb50 : b ≤ 50
    · refine ⟨refitP6_32, 89, 20, 50, by omega, by omega, refitP6_32_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_28, 89, 51, 100, by omega, by omega, refitP6_28_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb50 : b ≤ 50
    · refine ⟨refitP6_13, 89, 1, 50, by omega, by omega, refitP6_13_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_28, 89, 51, 100, by omega, by omega, refitP6_28_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP6_33, 89, 1, 100, by omega, by omega, refitP6_33_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_101 : schedule 2031 2600 9 101 130 67700000000000000 ⟨10812664089257110,54947557211583280,809291388446856⟩ 18549777537721908 6 refitP6_25 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP6_25_checked2031_2600,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP6_34, 95, 1, 2, by omega, by omega, refitP6_34_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb3 : b ≤ 3
    · refine ⟨refitP6_35, 95, 3, 3, by omega, by omega, refitP6_35_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb5 : b ≤ 5
    · refine ⟨refitP6_19, 93, 4, 5, by omega, by omega, refitP6_19_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb6 : b ≤ 6
    · refine ⟨refitP6_3, 93, 6, 6, by omega, by omega, refitP6_3_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP6_36, 90, 7, 8, by omega, by omega, refitP6_36_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP6_26, 89, 9, 9, by omega, by omega, refitP6_26_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb12 : b ≤ 12
    · refine ⟨refitP6_6, 89, 10, 12, by omega, by omega, refitP6_6_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb24 : b ≤ 24
    · refine ⟨refitP6_37, 89, 13, 24, by omega, by omega, refitP6_37_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb31 : b ≤ 31
    · refine ⟨refitP6_8, 89, 25, 31, by omega, by omega, refitP6_8_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb47 : b ≤ 47
    · refine ⟨refitP6_28, 89, 32, 47, by omega, by omega, refitP6_28_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb91 : b ≤ 91
    · refine ⟨refitP6_38, 89, 48, 91, by omega, by omega, refitP6_38_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb123 : b ≤ 123
    · refine ⟨refitP6_39, 89, 92, 123, by omega, by omega, refitP6_39_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_40, 89, 124, 130, by omega, by omega, refitP6_40_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb19 : b ≤ 19
    · refine ⟨refitP6_25, 89, 1, 19, by omega, by omega, refitP6_25_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb56 : b ≤ 56
    · refine ⟨refitP6_41, 89, 20, 56, by omega, by omega, refitP6_41_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_38, 89, 57, 130, by omega, by omega, refitP6_38_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb58 : b ≤ 58
    · refine ⟨refitP6_42, 89, 1, 58, by omega, by omega, refitP6_42_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_28, 89, 59, 130, by omega, by omega, refitP6_28_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb101 : b ≤ 101
    · refine ⟨refitP6_43, 89, 1, 101, by omega, by omega, refitP6_43_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_28, 89, 102, 130, by omega, by omega, refitP6_28_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_131 : schedule 2031 2600 9 131 190 67700000000000000 ⟨9534868763436320,39044415164142161,809874509034350⟩ 22329782287945080 6 refitP6_44 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP6_44_checked2031_2600,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP6_45, 93, 1, 2, by omega, by omega, refitP6_45_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb5 : b ≤ 5
    · refine ⟨refitP6_46, 93, 3, 5, by omega, by omega, refitP6_46_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb6 : b ≤ 6
    · refine ⟨refitP6_36, 90, 6, 6, by omega, by omega, refitP6_36_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP6_47, 89, 7, 8, by omega, by omega, refitP6_47_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb13 : b ≤ 13
    · refine ⟨refitP6_48, 89, 9, 13, by omega, by omega, refitP6_48_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb17 : b ≤ 17
    · refine ⟨refitP6_37, 89, 14, 17, by omega, by omega, refitP6_37_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb20 : b ≤ 20
    · refine ⟨refitP6_41, 89, 18, 20, by omega, by omega, refitP6_41_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb44 : b ≤ 44
    · refine ⟨refitP6_49, 89, 21, 44, by omega, by omega, refitP6_49_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb66 : b ≤ 66
    · refine ⟨refitP6_38, 89, 45, 66, by omega, by omega, refitP6_38_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb88 : b ≤ 88
    · refine ⟨refitP6_50, 89, 67, 88, by omega, by omega, refitP6_50_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_51, 89, 89, 190, by omega, by omega, refitP6_51_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb19 : b ≤ 19
    · refine ⟨refitP6_44, 89, 1, 19, by omega, by omega, refitP6_44_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb40 : b ≤ 40
    · refine ⟨refitP6_41, 89, 20, 40, by omega, by omega, refitP6_41_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb126 : b ≤ 126
    · refine ⟨refitP6_52, 89, 41, 126, by omega, by omega, refitP6_52_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_51, 89, 127, 190, by omega, by omega, refitP6_51_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb38 : b ≤ 38
    · refine ⟨refitP6_42, 89, 1, 38, by omega, by omega, refitP6_42_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb131 : b ≤ 131
    · refine ⟨refitP6_53, 89, 39, 131, by omega, by omega, refitP6_53_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_50, 89, 132, 190, by omega, by omega, refitP6_50_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb136 : b ≤ 136
    · refine ⟨refitP6_54, 89, 1, 136, by omega, by omega, refitP6_54_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_52, 89, 137, 190, by omega, by omega, refitP6_52_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_191 : schedule 2031 2600 9 191 300 67700000000000000 ⟨6114296585239919,32529403186383341,911309175938958⟩ 16951207665332782 6 refitP6_55 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP6_55_checked2031_2600,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP6_56, 93, 1, 2, by omega, by omega, refitP6_56_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb3 : b ≤ 3
    · refine ⟨refitP6_46, 93, 3, 3, by omega, by omega, refitP6_46_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb4 : b ≤ 4
    · refine ⟨refitP6_57, 91, 4, 4, by omega, by omega, refitP6_57_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb5 : b ≤ 5
    · refine ⟨refitP6_58, 91, 5, 5, by omega, by omega, refitP6_58_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb6 : b ≤ 6
    · refine ⟨refitP6_59, 89, 6, 6, by omega, by omega, refitP6_59_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP6_59, 89, 7, 8, by omega, by omega, refitP6_59_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb10 : b ≤ 10
    · refine ⟨refitP6_48, 89, 9, 10, by omega, by omega, refitP6_48_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb11 : b ≤ 11
    · refine ⟨refitP6_60, 89, 11, 11, by omega, by omega, refitP6_60_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb20 : b ≤ 20
    · refine ⟨refitP6_61, 89, 12, 20, by omega, by omega, refitP6_61_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb38 : b ≤ 38
    · refine ⟨refitP6_49, 89, 21, 38, by omega, by omega, refitP6_49_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb40 : b ≤ 40
    · refine ⟨refitP6_53, 89, 39, 40, by omega, by omega, refitP6_53_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb59 : b ≤ 59
    · refine ⟨refitP6_52, 89, 41, 59, by omega, by omega, refitP6_52_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb86 : b ≤ 86
    · refine ⟨refitP6_50, 89, 60, 86, by omega, by omega, refitP6_50_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb255 : b ≤ 255
    · refine ⟨refitP6_51, 89, 87, 255, by omega, by omega, refitP6_51_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_62, 89, 256, 300, by omega, by omega, refitP6_62_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb16 : b ≤ 16
    · refine ⟨refitP6_55, 89, 1, 16, by omega, by omega, refitP6_55_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb40 : b ≤ 40
    · refine ⟨refitP6_61, 89, 17, 40, by omega, by omega, refitP6_61_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb115 : b ≤ 115
    · refine ⟨refitP6_52, 89, 41, 115, by omega, by omega, refitP6_52_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_51, 89, 116, 300, by omega, by omega, refitP6_51_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb84 : b ≤ 84
    · refine ⟨refitP6_63, 89, 1, 84, by omega, by omega, refitP6_63_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_51, 89, 85, 300, by omega, by omega, refitP6_51_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb133 : b ≤ 133
    · refine ⟨refitP6_64, 89, 1, 133, by omega, by omega, refitP6_64_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_50, 89, 134, 300, by omega, by omega, refitP6_50_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_301 : schedule 2031 2600 9 301 398 67700000000000000 ⟨5882869867306366,38066239403475075,719776587044489⟩ 670990901726080 9 refitP6_65 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP6_65_checked2031_2600,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP6_66, 91, 1, 2, by omega, by omega, refitP6_66_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb4 : b ≤ 4
    · refine ⟨refitP6_67, 91, 3, 4, by omega, by omega, refitP6_67_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb5 : b ≤ 5
    · refine ⟨refitP6_68, 90, 5, 5, by omega, by omega, refitP6_68_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP6_59, 89, 6, 9, by omega, by omega, refitP6_59_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb21 : b ≤ 21
    · refine ⟨refitP6_69, 89, 10, 21, by omega, by omega, refitP6_69_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb37 : b ≤ 37
    · refine ⟨refitP6_70, 89, 22, 37, by omega, by omega, refitP6_70_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb40 : b ≤ 40
    · refine ⟨refitP6_71, 89, 38, 40, by omega, by omega, refitP6_71_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb51 : b ≤ 51
    · refine ⟨refitP6_52, 89, 41, 51, by omega, by omega, refitP6_52_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb68 : b ≤ 68
    · refine ⟨refitP6_50, 89, 52, 68, by omega, by omega, refitP6_50_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb121 : b ≤ 121
    · refine ⟨refitP6_72, 89, 69, 121, by omega, by omega, refitP6_72_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_73, 89, 122, 398, by omega, by omega, refitP6_73_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb36 : b ≤ 36
    · refine ⟨refitP6_65, 89, 1, 36, by omega, by omega, refitP6_65_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb78 : b ≤ 78
    · refine ⟨refitP6_71, 89, 37, 78, by omega, by omega, refitP6_71_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb230 : b ≤ 230
    · refine ⟨refitP6_72, 89, 79, 230, by omega, by omega, refitP6_72_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_73, 89, 231, 398, by omega, by omega, refitP6_73_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb104 : b ≤ 104
    · refine ⟨refitP6_74, 89, 1, 104, by omega, by omega, refitP6_74_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb340 : b ≤ 340
    · refine ⟨refitP6_51, 89, 105, 340, by omega, by omega, refitP6_51_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_73, 89, 341, 398, by omega, by omega, refitP6_73_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb150 : b ≤ 150
    · refine ⟨refitP6_71, 89, 1, 150, by omega, by omega, refitP6_71_checked2031_2600, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP6_72, 89, 151, 398, by omega, by omega, refitP6_72_checked2031_2600, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem projected2031_9 {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179050 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : 2031 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2600)
    (hp : Triad p 9 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 67700000000000000 := by
  by_cases b60 : a ≤ 60
  · exact schedule_count hlo hhi hl hh proof2031_9_1 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b70 : a ≤ 70
  · exact schedule_count hlo hhi hl hh proof2031_9_61 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b85 : a ≤ 85
  · exact schedule_count hlo hhi hl hh proof2031_9_71 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b100 : a ≤ 100
  · exact schedule_count hlo hhi hl hh proof2031_9_86 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b130 : a ≤ 130
  · exact schedule_count hlo hhi hl hh proof2031_9_101 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b190 : a ≤ 190
  · exact schedule_count hlo hhi hl hh proof2031_9_131 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b300 : a ≤ 300
  · exact schedule_count hlo hhi hl hh proof2031_9_191 hp ha hp0 (by omega) (by omega) hs hz
  · exact schedule_count hlo hhi hl hh proof2031_9_301 hp ha hp0 (by omega) (by omega) hs hz

end Koala7039.Projection.Cases

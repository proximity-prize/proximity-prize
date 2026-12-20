import ProximityPrize.SubmissionLower.PencilPremium7040
import ProximityPrize.SubmissionLower.ProjectionTable7039Refit7040RowsBundle000
import ProximityPrize.SubmissionLower.ProjectionTable7039Refit7040RowsBundle001

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem proof2601_5_1 : pencilSchedule 2601 2900 5 1 80 28800000000000000 ⟨10975251699005234,87920570950346043,10000000000000⟩ 0 1 refit39_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refit39_1_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb5 : b ≤ 5
    · refine ⟨refit39_2, 91, 1, 5, by omega, by omega, refit39_2_checked2601_2900, by decide +kernel, ?_⟩
      simp only [ite_self]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refit39_3, 91, 6, 8, by omega, by omega, refit39_3_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb27 : b ≤ 27
    · refine ⟨refit39_4, 89, 9, 27, by omega, by omega, refit39_4_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit39_5, 89, 28, 80, by omega, by omega, refit39_5_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refit39_1, 89, 1, 80, by omega, by omega, refit39_1_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_5_81 : pencilSchedule 2601 2900 5 81 398 28800000000000000 ⟨2076304327387848,32492107327510748,338929955123647⟩ 0 1 refit39_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refit39_1_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb5 : b ≤ 5
    · refine ⟨refit39_6, 89, 1, 5, by omega, by omega, refit39_6_checked2601_2900, by decide +kernel, ?_⟩
      simp only [ite_self]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refit39_7, 89, 6, 8, by omega, by omega, refit39_7_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb10 : b ≤ 10
    · refine ⟨refit39_8, 89, 9, 10, by omega, by omega, refit39_8_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb12 : b ≤ 12
    · refine ⟨refit39_9, 89, 11, 12, by omega, by omega, refit39_9_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb17 : b ≤ 17
    · refine ⟨refit39_10, 89, 13, 17, by omega, by omega, refit39_10_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb22 : b ≤ 22
    · refine ⟨refit39_11, 89, 18, 22, by omega, by omega, refit39_11_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb62 : b ≤ 62
    · refine ⟨refit39_12, 89, 23, 62, by omega, by omega, refit39_12_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb158 : b ≤ 158
    · refine ⟨refit39_13, 89, 63, 158, by omega, by omega, refit39_13_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit39_14, 89, 159, 398, by omega, by omega, refit39_14_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb28 : b ≤ 28
    · refine ⟨refit39_15, 89, 1, 28, by omega, by omega, refit39_15_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb126 : b ≤ 126
    · refine ⟨refit39_16, 89, 29, 126, by omega, by omega, refit39_16_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit39_14, 89, 127, 398, by omega, by omega, refit39_14_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_8_1 : pencilSchedule 2601 2900 8 1 80 39700000000000000 ⟨11095672479507370,113193453720031136,10000000000000⟩ 0 1 refit39_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refit39_1_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb5 : b ≤ 5
    · refine ⟨refit39_2, 92, 1, 5, by omega, by omega, refit39_2_checked2601_2900, by decide +kernel, ?_⟩
      simp only [ite_self]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refit39_3, 93, 6, 8, by omega, by omega, refit39_3_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb27 : b ≤ 27
    · refine ⟨refit39_4, 89, 9, 27, by omega, by omega, refit39_4_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit39_5, 89, 28, 80, by omega, by omega, refit39_5_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refit39_1, 89, 1, 80, by omega, by omega, refit39_1_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_8_81 : pencilSchedule 2601 2900 8 81 398 39700000000000000 ⟨2249211153502868,42588944320642268,437249843433339⟩ 0 1 refit39_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refit39_1_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb5 : b ≤ 5
    · refine ⟨refit39_6, 89, 1, 5, by omega, by omega, refit39_6_checked2601_2900, by decide +kernel, ?_⟩
      simp only [ite_self]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refit39_7, 89, 6, 8, by omega, by omega, refit39_7_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb10 : b ≤ 10
    · refine ⟨refit39_8, 89, 9, 10, by omega, by omega, refit39_8_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb13 : b ≤ 13
    · refine ⟨refit39_9, 89, 11, 13, by omega, by omega, refit39_9_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb19 : b ≤ 19
    · refine ⟨refit39_17, 89, 14, 19, by omega, by omega, refit39_17_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb52 : b ≤ 52
    · refine ⟨refit39_18, 89, 20, 52, by omega, by omega, refit39_18_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb146 : b ≤ 146
    · refine ⟨refit39_19, 89, 53, 146, by omega, by omega, refit39_19_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit39_14, 89, 147, 398, by omega, by omega, refit39_14_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb30 : b ≤ 30
    · refine ⟨refit39_15, 89, 1, 30, by omega, by omega, refit39_15_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb121 : b ≤ 121
    · refine ⟨refit39_16, 89, 31, 121, by omega, by omega, refit39_16_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit39_14, 89, 122, 398, by omega, by omega, refit39_14_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_4_1 : pencilSchedule 2901 3349 4 1 80 22000000000000000 ⟨10310260483709292,71038039902967291,10000000000000⟩ 0 1 refit39_20 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refit39_20_checked2901_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb5 : b ≤ 5
    · refine ⟨refit39_21, 89, 1, 5, by omega, by omega, refit39_21_checked2901_3349, by decide +kernel, ?_⟩
      simp only [ite_self]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refit39_22, 91, 6, 7, by omega, by omega, refit39_22_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb22 : b ≤ 22
    · refine ⟨refit39_23, 89, 8, 22, by omega, by omega, refit39_23_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit39_24, 89, 23, 80, by omega, by omega, refit39_24_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refit39_25, 89, 1, 80, by omega, by omega, refit39_25_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_4_81 : pencilSchedule 2901 3349 4 81 398 22000000000000000 ⟨1790472751255949,26096684286120561,313555261238185⟩ 0 1 refit39_20 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refit39_20_checked2901_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb5 : b ≤ 5
    · refine ⟨refit39_26, 89, 1, 5, by omega, by omega, refit39_26_checked2901_3349, by decide +kernel, ?_⟩
      simp only [ite_self]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refit39_27, 89, 6, 9, by omega, by omega, refit39_27_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb11 : b ≤ 11
    · refine ⟨refit39_28, 89, 10, 11, by omega, by omega, refit39_28_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb16 : b ≤ 16
    · refine ⟨refit39_29, 89, 12, 16, by omega, by omega, refit39_29_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb57 : b ≤ 57
    · refine ⟨refit39_30, 89, 17, 57, by omega, by omega, refit39_30_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit39_31, 89, 58, 398, by omega, by omega, refit39_31_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb32 : b ≤ 32
    · refine ⟨refit39_32, 89, 1, 32, by omega, by omega, refit39_32_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb304 : b ≤ 304
    · refine ⟨refit39_33, 89, 33, 304, by omega, by omega, refit39_33_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit39_31, 89, 305, 398, by omega, by omega, refit39_31_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_7_1 : pencilSchedule 2901 3349 7 1 80 30900000000000000 ⟨10541551918201466,30712705132232666,148964571798985⟩ 62378969129198848 7 refit39_32 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refit39_32_checked2901_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb5 : b ≤ 5
    · refine ⟨refit39_21, 91, 1, 5, by omega, by omega, refit39_21_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refit39_22, 93, 6, 7, by omega, by omega, refit39_22_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refit39_23, 89, 8, 8, by omega, by omega, refit39_23_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refit39_34, 89, 9, 9, by omega, by omega, refit39_34_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb11 : b ≤ 11
    · refine ⟨refit39_35, 89, 10, 11, by omega, by omega, refit39_35_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb16 : b ≤ 16
    · refine ⟨refit39_29, 89, 12, 16, by omega, by omega, refit39_29_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb24 : b ≤ 24
    · refine ⟨refit39_36, 89, 17, 24, by omega, by omega, refit39_36_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb34 : b ≤ 34
    · refine ⟨refit39_37, 89, 25, 34, by omega, by omega, refit39_37_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb50 : b ≤ 50
    · refine ⟨refit39_38, 89, 35, 50, by omega, by omega, refit39_38_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb65 : b ≤ 65
    · refine ⟨refit39_39, 89, 51, 65, by omega, by omega, refit39_39_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb78 : b ≤ 78
    · refine ⟨refit39_40, 89, 66, 78, by omega, by omega, refit39_40_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit39_41, 89, 79, 80, by omega, by omega, refit39_41_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb36 : b ≤ 36
    · refine ⟨refit39_32, 89, 1, 36, by omega, by omega, refit39_32_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit39_38, 89, 37, 80, by omega, by omega, refit39_38_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_7_81 : pencilSchedule 2901 3349 7 81 398 30900000000000000 ⟨2022109814937829,35192294559278583,399833858314929⟩ 0 1 refit39_42 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refit39_42_checked2901_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb5 : b ≤ 5
    · refine ⟨refit39_26, 89, 1, 5, by omega, by omega, refit39_26_checked2901_3349, by decide +kernel, ?_⟩
      simp only [ite_self]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refit39_27, 89, 6, 9, by omega, by omega, refit39_27_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb11 : b ≤ 11
    · refine ⟨refit39_35, 89, 10, 11, by omega, by omega, refit39_35_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb16 : b ≤ 16
    · refine ⟨refit39_29, 89, 12, 16, by omega, by omega, refit39_29_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb54 : b ≤ 54
    · refine ⟨refit39_30, 89, 17, 54, by omega, by omega, refit39_30_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb344 : b ≤ 344
    · refine ⟨refit39_31, 89, 55, 344, by omega, by omega, refit39_31_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit39_43, 89, 345, 398, by omega, by omega, refit39_43_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb34 : b ≤ 34
    · refine ⟨refit39_32, 89, 1, 34, by omega, by omega, refit39_32_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb266 : b ≤ 266
    · refine ⟨refit39_33, 89, 35, 266, by omega, by omega, refit39_33_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit39_43, 89, 267, 398, by omega, by omega, refit39_43_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_8_1 : pencilSchedule 2901 3349 8 1 80 31000000000000000 ⟨10541551918201466,33886667112664854,158229466600176⟩ 66209247269569576 7 refit39_32 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refit39_32_checked2901_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb5 : b ≤ 5
    · refine ⟨refit39_21, 91, 1, 5, by omega, by omega, refit39_21_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refit39_22, 93, 6, 7, by omega, by omega, refit39_22_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refit39_23, 89, 8, 8, by omega, by omega, refit39_23_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refit39_34, 89, 9, 9, by omega, by omega, refit39_34_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb11 : b ≤ 11
    · refine ⟨refit39_35, 89, 10, 11, by omega, by omega, refit39_35_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb16 : b ≤ 16
    · refine ⟨refit39_29, 89, 12, 16, by omega, by omega, refit39_29_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb24 : b ≤ 24
    · refine ⟨refit39_36, 89, 17, 24, by omega, by omega, refit39_36_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb34 : b ≤ 34
    · refine ⟨refit39_37, 89, 25, 34, by omega, by omega, refit39_37_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb50 : b ≤ 50
    · refine ⟨refit39_38, 89, 35, 50, by omega, by omega, refit39_38_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb65 : b ≤ 65
    · refine ⟨refit39_39, 89, 51, 65, by omega, by omega, refit39_39_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb79 : b ≤ 79
    · refine ⟨refit39_40, 89, 66, 79, by omega, by omega, refit39_40_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit39_41, 89, 80, 80, by omega, by omega, refit39_41_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb36 : b ≤ 36
    · refine ⟨refit39_32, 89, 1, 36, by omega, by omega, refit39_32_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit39_38, 89, 37, 80, by omega, by omega, refit39_38_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_8_81 : pencilSchedule 2901 3349 8 81 398 31000000000000000 ⟨2054925329313293,38277239574257695,427629159147023⟩ 0 1 refit39_42 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refit39_42_checked2901_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb5 : b ≤ 5
    · refine ⟨refit39_26, 89, 1, 5, by omega, by omega, refit39_26_checked2901_3349, by decide +kernel, ?_⟩
      simp only [ite_self]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refit39_27, 89, 6, 9, by omega, by omega, refit39_27_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb11 : b ≤ 11
    · refine ⟨refit39_35, 89, 10, 11, by omega, by omega, refit39_35_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb17 : b ≤ 17
    · refine ⟨refit39_29, 89, 12, 17, by omega, by omega, refit39_29_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb53 : b ≤ 53
    · refine ⟨refit39_30, 89, 18, 53, by omega, by omega, refit39_30_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb331 : b ≤ 331
    · refine ⟨refit39_31, 89, 54, 331, by omega, by omega, refit39_31_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit39_43, 89, 332, 398, by omega, by omega, refit39_43_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb35 : b ≤ 35
    · refine ⟨refit39_32, 89, 1, 35, by omega, by omega, refit39_32_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb257 : b ≤ 257
    · refine ⟨refit39_33, 89, 36, 257, by omega, by omega, refit39_33_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit39_43, 89, 258, 398, by omega, by omega, refit39_43_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3001_8_1 : pencilSchedule 3001 3349 8 1 80 32400000000000000 ⟨10036574493580466,34135350859852180,110238678866564⟩ 63563555179569472 7 refit39_44 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refit39_44_checked3001_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb5 : b ≤ 5
    · refine ⟨refit39_45, 91, 1, 5, by omega, by omega, refit39_45_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb6 : b ≤ 6
    · refine ⟨refit39_46, 93, 6, 6, by omega, by omega, refit39_46_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refit39_47, 89, 7, 7, by omega, by omega, refit39_47_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refit39_48, 89, 8, 8, by omega, by omega, refit39_48_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refit39_49, 89, 9, 9, by omega, by omega, refit39_49_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb13 : b ≤ 13
    · refine ⟨refit39_50, 89, 10, 13, by omega, by omega, refit39_50_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb19 : b ≤ 19
    · refine ⟨refit39_51, 89, 14, 19, by omega, by omega, refit39_51_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb31 : b ≤ 31
    · refine ⟨refit39_52, 89, 20, 31, by omega, by omega, refit39_52_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb48 : b ≤ 48
    · refine ⟨refit39_53, 89, 32, 48, by omega, by omega, refit39_53_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb64 : b ≤ 64
    · refine ⟨refit39_54, 89, 49, 64, by omega, by omega, refit39_54_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb73 : b ≤ 73
    · refine ⟨refit39_55, 89, 65, 73, by omega, by omega, refit39_55_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb79 : b ≤ 79
    · refine ⟨refit39_56, 89, 74, 79, by omega, by omega, refit39_56_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit39_57, 89, 80, 80, by omega, by omega, refit39_57_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb37 : b ≤ 37
    · refine ⟨refit39_44, 89, 1, 37, by omega, by omega, refit39_44_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit39_53, 89, 38, 80, by omega, by omega, refit39_53_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3001_8_81 : pencilSchedule 3001 3349 8 81 398 32400000000000000 ⟨1881608284948075,38142573301234196,427322140234472⟩ 0 1 refit39_58 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refit39_58_checked3001_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb5 : b ≤ 5
    · refine ⟨refit39_59, 89, 1, 5, by omega, by omega, refit39_59_checked3001_3349, by decide +kernel, ?_⟩
      simp only [ite_self]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refit39_60, 89, 6, 9, by omega, by omega, refit39_60_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb13 : b ≤ 13
    · refine ⟨refit39_50, 89, 10, 13, by omega, by omega, refit39_50_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb45 : b ≤ 45
    · refine ⟨refit39_61, 89, 14, 45, by omega, by omega, refit39_61_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb324 : b ≤ 324
    · refine ⟨refit39_62, 89, 46, 324, by omega, by omega, refit39_62_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit39_63, 89, 325, 398, by omega, by omega, refit39_63_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb39 : b ≤ 39
    · refine ⟨refit39_44, 89, 1, 39, by omega, by omega, refit39_44_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit39_62, 89, 40, 398, by omega, by omega, refit39_62_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_6_1 : pencilSchedule 2901 3349 6 1 80 28100000000000000 ⟨10425906200955378,71772119798705834,10000000000000⟩ 14010527399795038 5 refit39_42 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refit39_42_checked2901_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb5 : b ≤ 5
    · refine ⟨refit39_21, 90, 1, 5, by omega, by omega, refit39_21_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb6 : b ≤ 6
    · refine ⟨refit39_22, 92, 6, 6, by omega, by omega, refit39_22_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb14 : b ≤ 14
    · refine ⟨refit39_64, 89, 7, 14, by omega, by omega, refit39_64_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb42 : b ≤ 42
    · refine ⟨refit39_65, 89, 15, 42, by omega, by omega, refit39_65_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit39_38, 89, 43, 80, by omega, by omega, refit39_38_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refit39_32, 89, 1, 80, by omega, by omega, refit39_32_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_6_81 : pencilSchedule 2901 3349 6 81 398 28100000000000000 ⟨1976168094812181,32120475750049383,372038557482836⟩ 0 1 refit39_42 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refit39_42_checked2901_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb5 : b ≤ 5
    · refine ⟨refit39_26, 89, 1, 5, by omega, by omega, refit39_26_checked2901_3349, by decide +kernel, ?_⟩
      simp only [ite_self]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refit39_27, 89, 6, 9, by omega, by omega, refit39_27_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb11 : b ≤ 11
    · refine ⟨refit39_35, 89, 10, 11, by omega, by omega, refit39_35_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb16 : b ≤ 16
    · refine ⟨refit39_29, 89, 12, 16, by omega, by omega, refit39_29_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb55 : b ≤ 55
    · refine ⟨refit39_30, 89, 17, 55, by omega, by omega, refit39_30_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb361 : b ≤ 361
    · refine ⟨refit39_31, 89, 56, 361, by omega, by omega, refit39_31_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit39_43, 89, 362, 398, by omega, by omega, refit39_43_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb33 : b ≤ 33
    · refine ⟨refit39_32, 89, 1, 33, by omega, by omega, refit39_32_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb276 : b ≤ 276
    · refine ⟨refit39_33, 89, 34, 276, by omega, by omega, refit39_33_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit39_43, 89, 277, 398, by omega, by omega, refit39_43_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem projected2601_5_repriced {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179050 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : 2601 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2900)
    (hp : Pencil p 5 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 28800000000000000 := by
  by_cases hb : a ≤ 80
  · exact pencil_schedule_count hlo hhi hl hh proof2601_5_1 hp ha hp0 hp0 hb hs hz
  · exact pencil_schedule_count hlo hhi hl hh proof2601_5_81 hp ha hp0 (by omega) ham hs hz

theorem projected2601_5 {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179050 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : 2601 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2900)
    (hp : Pencil p 5 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 31200000000000000 := by
  exact (projected2601_5_repriced hlo hhi hl hh hp ha hp0 ham hs hz).trans (by decide)

theorem projected2601_8_repriced {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179050 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : 2601 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2900)
    (hp : Pencil p 8 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 39700000000000000 := by
  by_cases hb : a ≤ 80
  · exact pencil_schedule_count hlo hhi hl hh proof2601_8_1 hp ha hp0 hp0 hb hs hz
  · exact pencil_schedule_count hlo hhi hl hh proof2601_8_81 hp ha hp0 (by omega) ham hs hz

theorem projected2601_8 {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179050 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : 2601 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2900)
    (hp : Pencil p 8 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 41000000000000000 := by
  exact (projected2601_8_repriced hlo hhi hl hh hp ha hp0 ham hs hz).trans (by decide)

theorem projected2901_4 {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179050 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : 2901 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3349)
    (hp : Pencil p 4 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 22000000000000000 := by
  by_cases hb : a ≤ 80
  · exact pencil_schedule_count hlo hhi hl hh proof2901_4_1 hp ha hp0 hp0 hb hs hz
  · exact pencil_schedule_count hlo hhi hl hh proof2901_4_81 hp ha hp0 (by omega) ham hs hz

theorem projected2901_6 {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179050 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : 2901 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3349)
    (hp : Pencil p 6 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 28100000000000000 := by
  by_cases hb : a ≤ 80
  · exact pencil_schedule_count hlo hhi hl hh proof2901_6_1 hp ha hp0 hp0 hb hs hz
  · exact pencil_schedule_count hlo hhi hl hh proof2901_6_81 hp ha hp0 (by omega) ham hs hz

theorem projected2901_7 {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179050 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : 2901 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3349)
    (hp : Pencil p 7 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 30900000000000000 := by
  by_cases hb : a ≤ 80
  · exact pencil_schedule_count hlo hhi hl hh proof2901_7_1 hp ha hp0 hp0 hb hs hz
  · exact pencil_schedule_count hlo hhi hl hh proof2901_7_81 hp ha hp0 (by omega) ham hs hz

theorem projected2901_8_repriced {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179050 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : 2901 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3349)
    (hp : Pencil p 8 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 31000000000000000 := by
  by_cases hb : a ≤ 80
  · exact pencil_schedule_count hlo hhi hl hh proof2901_8_1 hp ha hp0 hp0 hb hs hz
  · exact pencil_schedule_count hlo hhi hl hh proof2901_8_81 hp ha hp0 (by omega) ham hs hz

theorem projected2901_8 {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179050 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : 2901 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3349)
    (hp : Pencil p 8 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 33170000000000000 := by
  exact (projected2901_8_repriced hlo hhi hl hh hp ha hp0 ham hs hz).trans (by decide)

theorem projected3001_8 {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179050 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : 3001 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3349)
    (hp : Pencil p 8 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 32400000000000000 := by
  by_cases hb : a ≤ 80
  · exact pencil_schedule_count hlo hhi hl hh proof3001_8_1 hp ha hp0 hp0 hb hs hz
  · exact pencil_schedule_count hlo hhi hl hh proof3001_8_81 hp ha hp0 (by omega) ham hs hz

end Koala7039.Projection

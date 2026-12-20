import ProximityPrize.SubmissionLower.ScaledFund7039
import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows1
import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows10
import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows11
import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows12
import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows13
import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows14
import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows15
import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows16
import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows17
import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows2
import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows3
import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows4
import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows5
import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows6
import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows7
import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows8
import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

theorem proofW14Eleven7040_1 : schedule 3101 3200 11 1 60 47000000000000000 ⟨11282637797176744,37487479861075796,179455471821328⟩ 63186032206888608 9 refit40_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refit40_1_checked3101_3200,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb4 : b ≤ 4
    · refine ⟨refit40_2, 93, 1, 4, by omega, by omega, refit40_2_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb6 : b ≤ 6
    · refine ⟨refit40_3, 94, 5, 6, by omega, by omega, refit40_3_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refit40_4, 89, 7, 9, by omega, by omega, refit40_4_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb12 : b ≤ 12
    · refine ⟨refit40_5, 89, 10, 12, by omega, by omega, refit40_5_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb16 : b ≤ 16
    · refine ⟨refit40_6, 89, 13, 16, by omega, by omega, refit40_6_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb22 : b ≤ 22
    · refine ⟨refit40_7, 89, 17, 22, by omega, by omega, refit40_7_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb29 : b ≤ 29
    · refine ⟨refit40_8, 89, 23, 29, by omega, by omega, refit40_8_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb38 : b ≤ 38
    · refine ⟨refit40_9, 89, 30, 38, by omega, by omega, refit40_9_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb47 : b ≤ 47
    · refine ⟨refit40_10, 89, 39, 47, by omega, by omega, refit40_10_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb55 : b ≤ 55
    · refine ⟨refit40_11, 89, 48, 55, by omega, by omega, refit40_11_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb58 : b ≤ 58
    · refine ⟨refit40_12, 89, 56, 58, by omega, by omega, refit40_12_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_13, 89, 59, 60, by omega, by omega, refit40_13_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refit40_1, 89, 1, 17, by omega, by omega, refit40_1_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb45 : b ≤ 45
    · refine ⟨refit40_14, 89, 18, 45, by omega, by omega, refit40_14_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_9, 89, 46, 60, by omega, by omega, refit40_9_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb52 : b ≤ 52
    · refine ⟨refit40_15, 89, 1, 52, by omega, by omega, refit40_15_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_7, 89, 53, 60, by omega, by omega, refit40_7_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refit40_16, 89, 1, 60, by omega, by omega, refit40_16_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proofW14Eleven7040_101 : schedule 3101 3200 11 101 130 47000000000000000 ⟨10917228487029776,14601448908515507,306915092261625⟩ 65635871447680376 7 refit40_17 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refit40_17_checked3101_3200,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refit40_18, 95, 1, 2, by omega, by omega, refit40_18_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb3 : b ≤ 3
    · refine ⟨refit40_19, 96, 3, 3, by omega, by omega, refit40_19_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refit40_20, 91, 4, 7, by omega, by omega, refit40_20_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb10 : b ≤ 10
    · refine ⟨refit40_21, 89, 8, 10, by omega, by omega, refit40_21_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb14 : b ≤ 14
    · refine ⟨refit40_22, 89, 11, 14, by omega, by omega, refit40_22_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb19 : b ≤ 19
    · refine ⟨refit40_23, 89, 15, 19, by omega, by omega, refit40_23_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb27 : b ≤ 27
    · refine ⟨refit40_24, 89, 20, 27, by omega, by omega, refit40_24_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb38 : b ≤ 38
    · refine ⟨refit40_25, 89, 28, 38, by omega, by omega, refit40_25_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb58 : b ≤ 58
    · refine ⟨refit40_26, 89, 39, 58, by omega, by omega, refit40_26_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb70 : b ≤ 70
    · refine ⟨refit40_27, 89, 59, 70, by omega, by omega, refit40_27_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb82 : b ≤ 82
    · refine ⟨refit40_28, 89, 71, 82, by omega, by omega, refit40_28_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb119 : b ≤ 119
    · refine ⟨refit40_29, 89, 83, 119, by omega, by omega, refit40_29_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_30, 89, 120, 130, by omega, by omega, refit40_30_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb13 : b ≤ 13
    · refine ⟨refit40_17, 89, 1, 13, by omega, by omega, refit40_17_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb37 : b ≤ 37
    · refine ⟨refit40_23, 89, 14, 37, by omega, by omega, refit40_23_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb112 : b ≤ 112
    · refine ⟨refit40_26, 89, 38, 112, by omega, by omega, refit40_26_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_27, 89, 113, 130, by omega, by omega, refit40_27_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb45 : b ≤ 45
    · refine ⟨refit40_31, 89, 1, 45, by omega, by omega, refit40_31_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_26, 89, 46, 130, by omega, by omega, refit40_26_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb98 : b ≤ 98
    · refine ⟨refit40_32, 89, 1, 98, by omega, by omega, refit40_32_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_25, 89, 99, 130, by omega, by omega, refit40_25_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proofW14Eleven7040_131 : schedule 3101 3200 11 131 190 47000000000000000 ⟨7921218717621026,13873509542267602,351107055015384⟩ 47638667657693712 5 refit40_33 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refit40_33_checked3101_3200,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refit40_34, 93, 1, 2, by omega, by omega, refit40_34_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb3 : b ≤ 3
    · refine ⟨refit40_35, 94, 3, 3, by omega, by omega, refit40_35_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb5 : b ≤ 5
    · refine ⟨refit40_36, 89, 4, 5, by omega, by omega, refit40_36_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb6 : b ≤ 6
    · refine ⟨refit40_37, 89, 6, 6, by omega, by omega, refit40_37_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refit40_38, 89, 7, 7, by omega, by omega, refit40_38_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refit40_39, 89, 8, 9, by omega, by omega, refit40_39_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb12 : b ≤ 12
    · refine ⟨refit40_40, 89, 10, 12, by omega, by omega, refit40_40_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb18 : b ≤ 18
    · refine ⟨refit40_41, 89, 13, 18, by omega, by omega, refit40_41_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb30 : b ≤ 30
    · refine ⟨refit40_42, 89, 19, 30, by omega, by omega, refit40_42_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb46 : b ≤ 46
    · refine ⟨refit40_43, 89, 31, 46, by omega, by omega, refit40_43_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb65 : b ≤ 65
    · refine ⟨refit40_44, 89, 47, 65, by omega, by omega, refit40_44_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb82 : b ≤ 82
    · refine ⟨refit40_45, 89, 66, 82, by omega, by omega, refit40_45_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb130 : b ≤ 130
    · refine ⟨refit40_46, 89, 83, 130, by omega, by omega, refit40_46_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_47, 89, 131, 190, by omega, by omega, refit40_47_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb15 : b ≤ 15
    · refine ⟨refit40_33, 89, 1, 15, by omega, by omega, refit40_33_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb47 : b ≤ 47
    · refine ⟨refit40_48, 89, 16, 47, by omega, by omega, refit40_48_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb125 : b ≤ 125
    · refine ⟨refit40_44, 89, 48, 125, by omega, by omega, refit40_44_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_46, 89, 126, 190, by omega, by omega, refit40_46_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb54 : b ≤ 54
    · refine ⟨refit40_49, 89, 1, 54, by omega, by omega, refit40_49_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_45, 89, 55, 190, by omega, by omega, refit40_45_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb98 : b ≤ 98
    · refine ⟨refit40_50, 89, 1, 98, by omega, by omega, refit40_50_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_44, 89, 99, 190, by omega, by omega, refit40_44_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proofW14Eleven7040_191 : schedule 3101 3200 11 191 300 47000000000000000 ⟨5359843229142363,12325027015890417,402579280252868⟩ 31122270990654628 10 refit40_51 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refit40_51_checked3101_3200,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refit40_52, 92, 1, 2, by omega, by omega, refit40_52_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb3 : b ≤ 3
    · refine ⟨refit40_53, 92, 3, 3, by omega, by omega, refit40_53_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refit40_54, 89, 4, 8, by omega, by omega, refit40_54_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb10 : b ≤ 10
    · refine ⟨refit40_55, 89, 9, 10, by omega, by omega, refit40_55_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb15 : b ≤ 15
    · refine ⟨refit40_56, 89, 11, 15, by omega, by omega, refit40_56_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb27 : b ≤ 27
    · refine ⟨refit40_57, 89, 16, 27, by omega, by omega, refit40_57_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb42 : b ≤ 42
    · refine ⟨refit40_58, 89, 28, 42, by omega, by omega, refit40_58_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb63 : b ≤ 63
    · refine ⟨refit40_59, 89, 43, 63, by omega, by omega, refit40_59_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb156 : b ≤ 156
    · refine ⟨refit40_60, 89, 64, 156, by omega, by omega, refit40_60_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_61, 89, 157, 300, by omega, by omega, refit40_61_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb19 : b ≤ 19
    · refine ⟨refit40_51, 89, 1, 19, by omega, by omega, refit40_51_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb58 : b ≤ 58
    · refine ⟨refit40_62, 89, 20, 58, by omega, by omega, refit40_62_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb279 : b ≤ 279
    · refine ⟨refit40_60, 89, 59, 279, by omega, by omega, refit40_60_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_61, 89, 280, 300, by omega, by omega, refit40_61_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb68 : b ≤ 68
    · refine ⟨refit40_63, 89, 1, 68, by omega, by omega, refit40_63_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_60, 89, 69, 300, by omega, by omega, refit40_60_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb99 : b ≤ 99
    · refine ⟨refit40_64, 89, 1, 99, by omega, by omega, refit40_64_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_60, 89, 100, 300, by omega, by omega, refit40_60_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proofW14Eleven7040_301 : schedule 3101 3200 11 301 398 47000000000000000 ⟨3714567108291160,13805235817725812,416345382682466⟩ 18610300173736404 13 refit40_65 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refit40_65_checked3101_3200,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refit40_66, 90, 1, 2, by omega, by omega, refit40_66_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb3 : b ≤ 3
    · refine ⟨refit40_67, 91, 3, 3, by omega, by omega, refit40_67_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb6 : b ≤ 6
    · refine ⟨refit40_68, 89, 4, 6, by omega, by omega, refit40_68_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb13 : b ≤ 13
    · refine ⟨refit40_69, 89, 7, 13, by omega, by omega, refit40_69_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb28 : b ≤ 28
    · refine ⟨refit40_70, 89, 14, 28, by omega, by omega, refit40_70_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb45 : b ≤ 45
    · refine ⟨refit40_71, 89, 29, 45, by omega, by omega, refit40_71_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb84 : b ≤ 84
    · refine ⟨refit40_72, 89, 46, 84, by omega, by omega, refit40_72_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_61, 89, 85, 398, by omega, by omega, refit40_61_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb25 : b ≤ 25
    · refine ⟨refit40_65, 89, 1, 25, by omega, by omega, refit40_65_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb83 : b ≤ 83
    · refine ⟨refit40_73, 89, 26, 83, by omega, by omega, refit40_73_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_61, 89, 84, 398, by omega, by omega, refit40_61_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb93 : b ≤ 93
    · refine ⟨refit40_74, 89, 1, 93, by omega, by omega, refit40_74_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_61, 89, 94, 398, by omega, by omega, refit40_61_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb119 : b ≤ 119
    · refine ⟨refit40_74, 89, 1, 119, by omega, by omega, refit40_74_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_61, 89, 120, 398, by omega, by omega, refit40_61_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proofW14Eleven7040_61 : schedule 3101 3200 11 61 70 47000000000000000 ⟨11282637797176744,23326829505808098,295994019245712⟩ 64487441143002304 9 refit40_75 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refit40_75_checked3101_3200,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb3 : b ≤ 3
    · refine ⟨refit40_2, 93, 1, 3, by omega, by omega, refit40_2_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb6 : b ≤ 6
    · refine ⟨refit40_76, 94, 4, 6, by omega, by omega, refit40_76_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refit40_77, 91, 7, 9, by omega, by omega, refit40_77_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb14 : b ≤ 14
    · refine ⟨refit40_78, 89, 10, 14, by omega, by omega, refit40_78_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb22 : b ≤ 22
    · refine ⟨refit40_79, 89, 15, 22, by omega, by omega, refit40_79_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb30 : b ≤ 30
    · refine ⟨refit40_80, 89, 23, 30, by omega, by omega, refit40_80_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb42 : b ≤ 42
    · refine ⟨refit40_81, 89, 31, 42, by omega, by omega, refit40_81_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb50 : b ≤ 50
    · refine ⟨refit40_82, 89, 43, 50, by omega, by omega, refit40_82_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb59 : b ≤ 59
    · refine ⟨refit40_83, 89, 51, 59, by omega, by omega, refit40_83_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb67 : b ≤ 67
    · refine ⟨refit40_84, 89, 60, 67, by omega, by omega, refit40_84_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_85, 89, 68, 70, by omega, by omega, refit40_85_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refit40_75, 89, 1, 17, by omega, by omega, refit40_75_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb45 : b ≤ 45
    · refine ⟨refit40_86, 89, 18, 45, by omega, by omega, refit40_86_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_81, 89, 46, 70, by omega, by omega, refit40_81_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb59 : b ≤ 59
    · refine ⟨refit40_87, 89, 1, 59, by omega, by omega, refit40_87_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_80, 89, 60, 70, by omega, by omega, refit40_80_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refit40_88, 89, 1, 70, by omega, by omega, refit40_88_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proofW14Eleven7040_71 : schedule 3101 3200 11 71 85 47000000000000000 ⟨11282637797176744,21646914734774163,254978131373215⟩ 66290403577653688 9 refit40_89 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refit40_89_checked3101_3200,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb3 : b ≤ 3
    · refine ⟨refit40_2, 93, 1, 3, by omega, by omega, refit40_2_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb6 : b ≤ 6
    · refine ⟨refit40_90, 94, 4, 6, by omega, by omega, refit40_90_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refit40_91, 91, 7, 9, by omega, by omega, refit40_91_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb14 : b ≤ 14
    · refine ⟨refit40_92, 89, 10, 14, by omega, by omega, refit40_92_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb21 : b ≤ 21
    · refine ⟨refit40_93, 89, 15, 21, by omega, by omega, refit40_93_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb27 : b ≤ 27
    · refine ⟨refit40_94, 89, 22, 27, by omega, by omega, refit40_94_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb36 : b ≤ 36
    · refine ⟨refit40_95, 89, 28, 36, by omega, by omega, refit40_95_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb49 : b ≤ 49
    · refine ⟨refit40_96, 89, 37, 49, by omega, by omega, refit40_96_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb59 : b ≤ 59
    · refine ⟨refit40_97, 89, 50, 59, by omega, by omega, refit40_97_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb66 : b ≤ 66
    · refine ⟨refit40_98, 89, 60, 66, by omega, by omega, refit40_98_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb79 : b ≤ 79
    · refine ⟨refit40_99, 89, 67, 79, by omega, by omega, refit40_99_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_100, 89, 80, 85, by omega, by omega, refit40_100_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refit40_89, 89, 1, 17, by omega, by omega, refit40_89_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb52 : b ≤ 52
    · refine ⟨refit40_101, 89, 18, 52, by omega, by omega, refit40_101_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_96, 89, 53, 85, by omega, by omega, refit40_96_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb54 : b ≤ 54
    · refine ⟨refit40_102, 89, 1, 54, by omega, by omega, refit40_102_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_95, 89, 55, 85, by omega, by omega, refit40_95_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refit40_103, 89, 1, 85, by omega, by omega, refit40_103_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proofW14Eleven7040_86 : schedule 3101 3200 11 86 100 47000000000000000 ⟨11282637797176744,19960795942591460,281056228927551⟩ 67898288077173416 9 refit40_104 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refit40_104_checked3101_3200,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb3 : b ≤ 3
    · refine ⟨refit40_2, 93, 1, 3, by omega, by omega, refit40_2_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refit40_105, 92, 4, 8, by omega, by omega, refit40_105_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refit40_106, 89, 9, 9, by omega, by omega, refit40_106_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb14 : b ≤ 14
    · refine ⟨refit40_107, 89, 10, 14, by omega, by omega, refit40_107_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb20 : b ≤ 20
    · refine ⟨refit40_108, 89, 15, 20, by omega, by omega, refit40_108_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb31 : b ≤ 31
    · refine ⟨refit40_109, 89, 21, 31, by omega, by omega, refit40_109_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb50 : b ≤ 50
    · refine ⟨refit40_110, 89, 32, 50, by omega, by omega, refit40_110_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb75 : b ≤ 75
    · refine ⟨refit40_111, 89, 51, 75, by omega, by omega, refit40_111_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb93 : b ≤ 93
    · refine ⟨refit40_112, 89, 76, 93, by omega, by omega, refit40_112_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_113, 89, 94, 100, by omega, by omega, refit40_113_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refit40_104, 89, 1, 17, by omega, by omega, refit40_104_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb51 : b ≤ 51
    · refine ⟨refit40_114, 89, 18, 51, by omega, by omega, refit40_114_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_111, 89, 52, 100, by omega, by omega, refit40_111_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb53 : b ≤ 53
    · refine ⟨refit40_115, 89, 1, 53, by omega, by omega, refit40_115_checked3101_3200, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refit40_110, 89, 54, 100, by omega, by omega, refit40_110_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refit40_116, 89, 1, 100, by omega, by omega, refit40_116_checked3101_3200, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem projected3101_11_w14 {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179050 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : 3101 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3200)
    (hp : Triad p 11 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 47000000000000000 := by
  by_cases b60 : a ≤ 60
  · exact schedule_count hlo hhi hl hh proofW14Eleven7040_1 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b70 : a ≤ 70
  · exact schedule_count hlo hhi hl hh proofW14Eleven7040_61 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b85 : a ≤ 85
  · exact schedule_count hlo hhi hl hh proofW14Eleven7040_71 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b100 : a ≤ 100
  · exact schedule_count hlo hhi hl hh proofW14Eleven7040_86 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b130 : a ≤ 130
  · exact schedule_count hlo hhi hl hh proofW14Eleven7040_101 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b190 : a ≤ 190
  · exact schedule_count hlo hhi hl hh proofW14Eleven7040_131 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b300 : a ≤ 300
  · exact schedule_count hlo hhi hl hh proofW14Eleven7040_191 hp ha hp0 (by omega) (by omega) hs hz
  · exact schedule_count hlo hhi hl hh proofW14Eleven7040_301 hp ha hp0 (by omega) (by omega) hs hz

#print axioms projected3101_11_w14

end Koala7039.Projection.Cases

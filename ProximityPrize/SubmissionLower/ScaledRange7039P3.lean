import ProximityPrize.SubmissionLower.ScaledFund7039
import ProximityPrize.SubmissionLower.ScaledRange7039P3Refit7040RowsBundle000
import ProximityPrize.SubmissionLower.ScaledRange7039P3Refit7040RowsBundle001
import ProximityPrize.SubmissionLower.ScaledRange7039P3Refit7040RowsBundle002

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

theorem proof3201_11_1_1_56 : schedule 3201 3349 11 1 56 42950000000000000 ⟨10792417181560236,32542432544972288,197184656054604⟩ 61455757736938128 8 refitP3_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP3_1_checked3201_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb4 : b ≤ 4
    · refine ⟨refitP3_2, 92, 1, 4, by omega, by omega, refitP3_2_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb5 : b ≤ 5
    · refine ⟨refitP3_3, 94, 5, 5, by omega, by omega, refitP3_3_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP3_4, 91, 6, 8, by omega, by omega, refitP3_4_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP3_5, 89, 9, 9, by omega, by omega, refitP3_5_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb11 : b ≤ 11
    · refine ⟨refitP3_6, 89, 10, 11, by omega, by omega, refitP3_6_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb13 : b ≤ 13
    · refine ⟨refitP3_7, 89, 12, 13, by omega, by omega, refitP3_7_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb17 : b ≤ 17
    · refine ⟨refitP3_8, 89, 14, 17, by omega, by omega, refitP3_8_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb23 : b ≤ 23
    · refine ⟨refitP3_9, 89, 18, 23, by omega, by omega, refitP3_9_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb27 : b ≤ 27
    · refine ⟨refitP3_10, 89, 24, 27, by omega, by omega, refitP3_10_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb34 : b ≤ 34
    · refine ⟨refitP3_11, 89, 28, 34, by omega, by omega, refitP3_11_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb41 : b ≤ 41
    · refine ⟨refitP3_12, 89, 35, 41, by omega, by omega, refitP3_12_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb49 : b ≤ 49
    · refine ⟨refitP3_13, 89, 42, 49, by omega, by omega, refitP3_13_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb52 : b ≤ 52
    · refine ⟨refitP3_14, 89, 50, 52, by omega, by omega, refitP3_14_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_15, 89, 53, 56, by omega, by omega, refitP3_15_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb15 : b ≤ 15
    · refine ⟨refitP3_1, 89, 1, 15, by omega, by omega, refitP3_1_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb39 : b ≤ 39
    · refine ⟨refitP3_16, 89, 16, 39, by omega, by omega, refitP3_16_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_11, 89, 40, 56, by omega, by omega, refitP3_11_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb50 : b ≤ 50
    · refine ⟨refitP3_17, 89, 1, 50, by omega, by omega, refitP3_17_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_16, 89, 51, 56, by omega, by omega, refitP3_16_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP3_18, 89, 1, 56, by omega, by omega, refitP3_18_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_11_1 : schedule 3201 3349 11 57 60 42950000000000000 ⟨10792417181560236,24572064021578523,226333153663617⟩ 58085956160748512 9 refitP3_19 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP3_19_checked3201_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb3 : b ≤ 3
    · refine ⟨refitP3_2, 92, 1, 3, by omega, by omega, refitP3_2_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb5 : b ≤ 5
    · refine ⟨refitP3_20, 94, 4, 5, by omega, by omega, refitP3_20_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP3_21, 91, 6, 9, by omega, by omega, refitP3_21_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb14 : b ≤ 14
    · refine ⟨refitP3_22, 89, 10, 14, by omega, by omega, refitP3_22_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb22 : b ≤ 22
    · refine ⟨refitP3_23, 89, 15, 22, by omega, by omega, refitP3_23_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb29 : b ≤ 29
    · refine ⟨refitP3_24, 89, 23, 29, by omega, by omega, refitP3_24_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb41 : b ≤ 41
    · refine ⟨refitP3_25, 89, 30, 41, by omega, by omega, refitP3_25_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb46 : b ≤ 46
    · refine ⟨refitP3_26, 89, 42, 46, by omega, by omega, refitP3_26_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb54 : b ≤ 54
    · refine ⟨refitP3_27, 89, 47, 54, by omega, by omega, refitP3_27_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb58 : b ≤ 58
    · refine ⟨refitP3_28, 89, 55, 58, by omega, by omega, refitP3_28_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_29, 89, 59, 60, by omega, by omega, refitP3_29_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refitP3_19, 89, 1, 17, by omega, by omega, refitP3_19_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb51 : b ≤ 51
    · refine ⟨refitP3_30, 89, 18, 51, by omega, by omega, refitP3_30_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_26, 89, 52, 60, by omega, by omega, refitP3_26_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb59 : b ≤ 59
    · refine ⟨refitP3_31, 89, 1, 59, by omega, by omega, refitP3_31_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_23, 89, 60, 60, by omega, by omega, refitP3_23_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP3_32, 89, 1, 60, by omega, by omega, refitP3_32_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_11_61 : schedule 3201 3349 11 61 70 42950000000000000 ⟨10792417181560236,23426770021796843,225521932399497⟩ 59233683824322552 9 refitP3_33 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP3_33_checked3201_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb3 : b ≤ 3
    · refine ⟨refitP3_2, 92, 1, 3, by omega, by omega, refitP3_2_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb5 : b ≤ 5
    · refine ⟨refitP3_34, 94, 4, 5, by omega, by omega, refitP3_34_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP3_35, 91, 6, 9, by omega, by omega, refitP3_35_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb14 : b ≤ 14
    · refine ⟨refitP3_36, 89, 10, 14, by omega, by omega, refitP3_36_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb21 : b ≤ 21
    · refine ⟨refitP3_37, 89, 15, 21, by omega, by omega, refitP3_37_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb28 : b ≤ 28
    · refine ⟨refitP3_38, 89, 22, 28, by omega, by omega, refitP3_38_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb40 : b ≤ 40
    · refine ⟨refitP3_39, 89, 29, 40, by omega, by omega, refitP3_39_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb50 : b ≤ 50
    · refine ⟨refitP3_40, 89, 41, 50, by omega, by omega, refitP3_40_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb58 : b ≤ 58
    · refine ⟨refitP3_41, 89, 51, 58, by omega, by omega, refitP3_41_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb64 : b ≤ 64
    · refine ⟨refitP3_42, 89, 59, 64, by omega, by omega, refitP3_42_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb67 : b ≤ 67
    · refine ⟨refitP3_43, 89, 65, 67, by omega, by omega, refitP3_43_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_44, 89, 68, 70, by omega, by omega, refitP3_44_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refitP3_33, 89, 1, 17, by omega, by omega, refitP3_33_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb52 : b ≤ 52
    · refine ⟨refitP3_45, 89, 18, 52, by omega, by omega, refitP3_45_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_39, 89, 53, 70, by omega, by omega, refitP3_39_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb58 : b ≤ 58
    · refine ⟨refitP3_46, 89, 1, 58, by omega, by omega, refitP3_46_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_45, 89, 59, 70, by omega, by omega, refitP3_45_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP3_47, 89, 1, 70, by omega, by omega, refitP3_47_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_11_71 : schedule 3201 3349 11 71 85 42950000000000000 ⟨10792417181560236,21611586071549805,237481467448595⟩ 61012989169422296 9 refitP3_48 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP3_48_checked3201_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb3 : b ≤ 3
    · refine ⟨refitP3_2, 92, 1, 3, by omega, by omega, refitP3_2_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb5 : b ≤ 5
    · refine ⟨refitP3_49, 94, 4, 5, by omega, by omega, refitP3_49_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP3_50, 91, 6, 9, by omega, by omega, refitP3_50_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb15 : b ≤ 15
    · refine ⟨refitP3_51, 89, 10, 15, by omega, by omega, refitP3_51_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb23 : b ≤ 23
    · refine ⟨refitP3_52, 89, 16, 23, by omega, by omega, refitP3_52_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb32 : b ≤ 32
    · refine ⟨refitP3_53, 89, 24, 32, by omega, by omega, refitP3_53_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb47 : b ≤ 47
    · refine ⟨refitP3_54, 89, 33, 47, by omega, by omega, refitP3_54_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb63 : b ≤ 63
    · refine ⟨refitP3_55, 89, 48, 63, by omega, by omega, refitP3_55_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb74 : b ≤ 74
    · refine ⟨refitP3_56, 89, 64, 74, by omega, by omega, refitP3_56_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_57, 89, 75, 85, by omega, by omega, refitP3_57_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refitP3_48, 89, 1, 17, by omega, by omega, refitP3_48_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb51 : b ≤ 51
    · refine ⟨refitP3_58, 89, 18, 51, by omega, by omega, refitP3_58_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_54, 89, 52, 85, by omega, by omega, refitP3_54_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb55 : b ≤ 55
    · refine ⟨refitP3_59, 89, 1, 55, by omega, by omega, refitP3_59_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_53, 89, 56, 85, by omega, by omega, refitP3_53_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP3_60, 89, 1, 85, by omega, by omega, refitP3_60_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_11_86 : schedule 3201 3349 11 86 100 42950000000000000 ⟨10792417181560236,17152153946786947,250266381570793⟩ 65434066551818560 9 refitP3_61 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP3_61_checked3201_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb3 : b ≤ 3
    · refine ⟨refitP3_2, 92, 1, 3, by omega, by omega, refitP3_2_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refitP3_62, 92, 4, 7, by omega, by omega, refitP3_62_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP3_63, 89, 8, 9, by omega, by omega, refitP3_63_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb13 : b ≤ 13
    · refine ⟨refitP3_64, 89, 10, 13, by omega, by omega, refitP3_64_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb17 : b ≤ 17
    · refine ⟨refitP3_65, 89, 14, 17, by omega, by omega, refitP3_65_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb26 : b ≤ 26
    · refine ⟨refitP3_66, 89, 18, 26, by omega, by omega, refitP3_66_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb37 : b ≤ 37
    · refine ⟨refitP3_67, 89, 27, 37, by omega, by omega, refitP3_67_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb56 : b ≤ 56
    · refine ⟨refitP3_68, 89, 38, 56, by omega, by omega, refitP3_68_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb70 : b ≤ 70
    · refine ⟨refitP3_69, 89, 57, 70, by omega, by omega, refitP3_69_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb76 : b ≤ 76
    · refine ⟨refitP3_70, 89, 71, 76, by omega, by omega, refitP3_70_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_71, 89, 77, 100, by omega, by omega, refitP3_71_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refitP3_61, 89, 1, 17, by omega, by omega, refitP3_61_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb52 : b ≤ 52
    · refine ⟨refitP3_66, 89, 18, 52, by omega, by omega, refitP3_66_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_68, 89, 53, 100, by omega, by omega, refitP3_68_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb47 : b ≤ 47
    · refine ⟨refitP3_72, 89, 1, 47, by omega, by omega, refitP3_72_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_67, 89, 48, 100, by omega, by omega, refitP3_67_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb97 : b ≤ 97
    · refine ⟨refitP3_73, 89, 1, 97, by omega, by omega, refitP3_73_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_66, 89, 98, 100, by omega, by omega, refitP3_66_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_11_101 : schedule 3201 3349 11 101 130 42950000000000000 ⟨10792417181560238,13068763663627056,285862276571624⟩ 58246622163736600 7 refitP3_74 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP3_74_checked3201_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP3_2, 92, 1, 2, by omega, by omega, refitP3_2_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb3 : b ≤ 3
    · refine ⟨refitP3_75, 96, 3, 3, by omega, by omega, refitP3_75_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refitP3_76, 91, 4, 7, by omega, by omega, refitP3_76_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP3_77, 89, 8, 9, by omega, by omega, refitP3_77_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb11 : b ≤ 11
    · refine ⟨refitP3_78, 89, 10, 11, by omega, by omega, refitP3_78_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb15 : b ≤ 15
    · refine ⟨refitP3_79, 89, 12, 15, by omega, by omega, refitP3_79_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb23 : b ≤ 23
    · refine ⟨refitP3_80, 89, 16, 23, by omega, by omega, refitP3_80_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb33 : b ≤ 33
    · refine ⟨refitP3_81, 89, 24, 33, by omega, by omega, refitP3_81_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb52 : b ≤ 52
    · refine ⟨refitP3_82, 89, 34, 52, by omega, by omega, refitP3_82_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb68 : b ≤ 68
    · refine ⟨refitP3_83, 89, 53, 68, by omega, by omega, refitP3_83_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb101 : b ≤ 101
    · refine ⟨refitP3_84, 89, 69, 101, by omega, by omega, refitP3_84_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_85, 89, 102, 130, by omega, by omega, refitP3_85_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb13 : b ≤ 13
    · refine ⟨refitP3_74, 89, 1, 13, by omega, by omega, refitP3_74_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb34 : b ≤ 34
    · refine ⟨refitP3_86, 89, 14, 34, by omega, by omega, refitP3_86_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb100 : b ≤ 100
    · refine ⟨refitP3_82, 89, 35, 100, by omega, by omega, refitP3_82_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_83, 89, 101, 130, by omega, by omega, refitP3_83_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb43 : b ≤ 43
    · refine ⟨refitP3_87, 89, 1, 43, by omega, by omega, refitP3_87_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_82, 89, 44, 130, by omega, by omega, refitP3_82_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb94 : b ≤ 94
    · refine ⟨refitP3_88, 89, 1, 94, by omega, by omega, refitP3_88_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_82, 89, 95, 130, by omega, by omega, refitP3_82_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_11_131 : schedule 3201 3349 11 131 190 42950000000000000 ⟨7756536417414455,12489300047533677,357417547523976⟩ 48271135412867168 5 refitP3_89 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP3_89_checked3201_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP3_90, 93, 1, 2, by omega, by omega, refitP3_90_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb5 : b ≤ 5
    · refine ⟨refitP3_91, 92, 3, 5, by omega, by omega, refitP3_91_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb6 : b ≤ 6
    · refine ⟨refitP3_92, 89, 6, 6, by omega, by omega, refitP3_92_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refitP3_93, 89, 7, 7, by omega, by omega, refitP3_93_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP3_94, 89, 8, 8, by omega, by omega, refitP3_94_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb11 : b ≤ 11
    · refine ⟨refitP3_95, 89, 9, 11, by omega, by omega, refitP3_95_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb17 : b ≤ 17
    · refine ⟨refitP3_96, 89, 12, 17, by omega, by omega, refitP3_96_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb29 : b ≤ 29
    · refine ⟨refitP3_97, 89, 18, 29, by omega, by omega, refitP3_97_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb43 : b ≤ 43
    · refine ⟨refitP3_98, 89, 30, 43, by omega, by omega, refitP3_98_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb75 : b ≤ 75
    · refine ⟨refitP3_99, 89, 44, 75, by omega, by omega, refitP3_99_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_100, 89, 76, 190, by omega, by omega, refitP3_100_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb15 : b ≤ 15
    · refine ⟨refitP3_89, 89, 1, 15, by omega, by omega, refitP3_89_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb47 : b ≤ 47
    · refine ⟨refitP3_101, 89, 16, 47, by omega, by omega, refitP3_101_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb149 : b ≤ 149
    · refine ⟨refitP3_102, 89, 48, 149, by omega, by omega, refitP3_102_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_100, 89, 150, 190, by omega, by omega, refitP3_100_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb55 : b ≤ 55
    · refine ⟨refitP3_103, 89, 1, 55, by omega, by omega, refitP3_103_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_99, 89, 56, 190, by omega, by omega, refitP3_99_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb97 : b ≤ 97
    · refine ⟨refitP3_104, 89, 1, 97, by omega, by omega, refitP3_104_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_99, 89, 98, 190, by omega, by omega, refitP3_99_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_11_191 : schedule 3201 3349 11 191 300 42950000000000000 ⟨5202200782990426,11109539521872500,406296980920748⟩ 31625221187702644 10 refitP3_105 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP3_105_checked3201_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP3_106, 92, 1, 2, by omega, by omega, refitP3_106_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb3 : b ≤ 3
    · refine ⟨refitP3_107, 92, 3, 3, by omega, by omega, refitP3_107_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP3_108, 89, 4, 8, by omega, by omega, refitP3_108_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb10 : b ≤ 10
    · refine ⟨refitP3_109, 89, 9, 10, by omega, by omega, refitP3_109_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb15 : b ≤ 15
    · refine ⟨refitP3_110, 89, 11, 15, by omega, by omega, refitP3_110_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb26 : b ≤ 26
    · refine ⟨refitP3_111, 89, 16, 26, by omega, by omega, refitP3_111_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb39 : b ≤ 39
    · refine ⟨refitP3_112, 89, 27, 39, by omega, by omega, refitP3_112_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb75 : b ≤ 75
    · refine ⟨refitP3_113, 89, 40, 75, by omega, by omega, refitP3_113_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_114, 89, 76, 300, by omega, by omega, refitP3_114_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb19 : b ≤ 19
    · refine ⟨refitP3_105, 89, 1, 19, by omega, by omega, refitP3_105_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb66 : b ≤ 66
    · refine ⟨refitP3_115, 89, 20, 66, by omega, by omega, refitP3_115_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_114, 89, 67, 300, by omega, by omega, refitP3_114_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb77 : b ≤ 77
    · refine ⟨refitP3_116, 89, 1, 77, by omega, by omega, refitP3_116_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_114, 89, 78, 300, by omega, by omega, refitP3_114_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb128 : b ≤ 128
    · refine ⟨refitP3_117, 89, 1, 128, by omega, by omega, refitP3_117_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_114, 89, 129, 300, by omega, by omega, refitP3_114_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_11_301 : schedule 3201 3349 11 301 398 42950000000000000 ⟨3587790075527660,12422088717484020,419491373620153⟩ 19411864555192812 13 refitP3_118 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP3_118_checked3201_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP3_119, 90, 1, 2, by omega, by omega, refitP3_119_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb3 : b ≤ 3
    · refine ⟨refitP3_120, 91, 3, 3, by omega, by omega, refitP3_120_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refitP3_121, 89, 4, 7, by omega, by omega, refitP3_121_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb13 : b ≤ 13
    · refine ⟨refitP3_122, 89, 8, 13, by omega, by omega, refitP3_122_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb28 : b ≤ 28
    · refine ⟨refitP3_123, 89, 14, 28, by omega, by omega, refitP3_123_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb59 : b ≤ 59
    · refine ⟨refitP3_124, 89, 29, 59, by omega, by omega, refitP3_124_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb169 : b ≤ 169
    · refine ⟨refitP3_125, 89, 60, 169, by omega, by omega, refitP3_125_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_114, 89, 170, 398, by omega, by omega, refitP3_114_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb25 : b ≤ 25
    · refine ⟨refitP3_118, 89, 1, 25, by omega, by omega, refitP3_118_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb80 : b ≤ 80
    · refine ⟨refitP3_126, 89, 26, 80, by omega, by omega, refitP3_126_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_114, 89, 81, 398, by omega, by omega, refitP3_114_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb90 : b ≤ 90
    · refine ⟨refitP3_127, 89, 1, 90, by omega, by omega, refitP3_127_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_114, 89, 91, 398, by omega, by omega, refitP3_114_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb130 : b ≤ 130
    · refine ⟨refitP3_117, 89, 1, 130, by omega, by omega, refitP3_117_checked3201_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP3_125, 89, 131, 398, by omega, by omega, refitP3_125_checked3201_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem projected3201_11 {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179050 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : 3201 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3349)
    (hp : Triad p 11 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 42950000000000000 := by
  by_cases b60 : a ≤ 60
  · by_cases hsection56 : a ≤ 56
    · exact schedule_count hlo hhi hl hh proof3201_11_1_1_56 hp ha hp0 (by omega) (by omega) hs hz
    · exact schedule_count hlo hhi hl hh proof3201_11_1 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b70 : a ≤ 70
  · exact schedule_count hlo hhi hl hh proof3201_11_61 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b85 : a ≤ 85
  · exact schedule_count hlo hhi hl hh proof3201_11_71 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b100 : a ≤ 100
  · exact schedule_count hlo hhi hl hh proof3201_11_86 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b130 : a ≤ 130
  · exact schedule_count hlo hhi hl hh proof3201_11_101 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b190 : a ≤ 190
  · exact schedule_count hlo hhi hl hh proof3201_11_131 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b300 : a ≤ 300
  · exact schedule_count hlo hhi hl hh proof3201_11_191 hp ha hp0 (by omega) (by omega) hs hz
  · exact schedule_count hlo hhi hl hh proof3201_11_301 hp ha hp0 (by omega) (by omega) hs hz

end Koala7039.Projection.Cases

import ProximityPrize.SubmissionLower.ScaledFund7039
import ProximityPrize.SubmissionLower.ScaledRange7039P1Refit7040RowsBundle000
import ProximityPrize.SubmissionLower.ScaledRange7039P1Refit7040RowsBundle001
import ProximityPrize.SubmissionLower.ScaledRange7039P1Refit7040RowsBundle002

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

theorem proof2901_9_1_1_42 : schedule 2901 3349 9 1 42 41060000000000000 ⟨12184348141506172,33486792229967368,188292941881822⟩ 61061140696998696 8 refitP1_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP1_1_checked2901_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb4 : b ≤ 4
    · refine ⟨refitP1_2, 92, 1, 4, by omega, by omega, refitP1_2_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refitP1_3, 93, 5, 7, by omega, by omega, refitP1_3_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP1_4, 91, 8, 8, by omega, by omega, refitP1_4_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb10 : b ≤ 10
    · refine ⟨refitP1_5, 89, 9, 10, by omega, by omega, refitP1_5_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb13 : b ≤ 13
    · refine ⟨refitP1_6, 89, 11, 13, by omega, by omega, refitP1_6_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb17 : b ≤ 17
    · refine ⟨refitP1_7, 89, 14, 17, by omega, by omega, refitP1_7_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb22 : b ≤ 22
    · refine ⟨refitP1_8, 89, 18, 22, by omega, by omega, refitP1_8_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb29 : b ≤ 29
    · refine ⟨refitP1_9, 89, 23, 29, by omega, by omega, refitP1_9_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb33 : b ≤ 33
    · refine ⟨refitP1_10, 89, 30, 33, by omega, by omega, refitP1_10_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb41 : b ≤ 41
    · refine ⟨refitP1_11, 89, 34, 41, by omega, by omega, refitP1_11_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_12, 89, 42, 42, by omega, by omega, refitP1_12_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb15 : b ≤ 15
    · refine ⟨refitP1_1, 89, 1, 15, by omega, by omega, refitP1_1_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_13, 89, 16, 42, by omega, by omega, refitP1_13_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP1_14, 89, 1, 42, by omega, by omega, refitP1_14_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP1_15, 89, 1, 42, by omega, by omega, refitP1_15_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_9_1 : schedule 2901 3349 9 43 60 41060000000000000 ⟨12184348141506172,32048756893548104,165387799202164⟩ 62590796604136592 6 refitP1_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP1_1_checked2901_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb4 : b ≤ 4
    · refine ⟨refitP1_2, 92, 1, 4, by omega, by omega, refitP1_2_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb6 : b ≤ 6
    · refine ⟨refitP1_16, 93, 5, 6, by omega, by omega, refitP1_16_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refitP1_17, 89, 7, 7, by omega, by omega, refitP1_17_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP1_18, 89, 8, 8, by omega, by omega, refitP1_18_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb10 : b ≤ 10
    · refine ⟨refitP1_19, 89, 9, 10, by omega, by omega, refitP1_19_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb15 : b ≤ 15
    · refine ⟨refitP1_20, 89, 11, 15, by omega, by omega, refitP1_20_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb21 : b ≤ 21
    · refine ⟨refitP1_21, 89, 16, 21, by omega, by omega, refitP1_21_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb31 : b ≤ 31
    · refine ⟨refitP1_22, 89, 22, 31, by omega, by omega, refitP1_22_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb40 : b ≤ 40
    · refine ⟨refitP1_23, 89, 32, 40, by omega, by omega, refitP1_23_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb47 : b ≤ 47
    · refine ⟨refitP1_24, 89, 41, 47, by omega, by omega, refitP1_24_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb52 : b ≤ 52
    · refine ⟨refitP1_25, 89, 48, 52, by omega, by omega, refitP1_25_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb57 : b ≤ 57
    · refine ⟨refitP1_26, 89, 53, 57, by omega, by omega, refitP1_26_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb59 : b ≤ 59
    · refine ⟨refitP1_27, 89, 58, 59, by omega, by omega, refitP1_27_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_28, 89, 60, 60, by omega, by omega, refitP1_28_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb14 : b ≤ 14
    · refine ⟨refitP1_1, 89, 1, 14, by omega, by omega, refitP1_1_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb42 : b ≤ 42
    · refine ⟨refitP1_21, 89, 15, 42, by omega, by omega, refitP1_21_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_22, 89, 43, 60, by omega, by omega, refitP1_22_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb56 : b ≤ 56
    · refine ⟨refitP1_29, 89, 1, 56, by omega, by omega, refitP1_29_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_21, 89, 57, 60, by omega, by omega, refitP1_21_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP1_30, 89, 1, 60, by omega, by omega, refitP1_30_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_9_61 : schedule 2901 3349 9 61 70 41060000000000000 ⟨12013715652515594,20640944386018696,321011489719628⟩ 64207035359253072 9 refitP1_31 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP1_31_checked2901_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb3 : b ≤ 3
    · refine ⟨refitP1_32, 93, 1, 3, by omega, by omega, refitP1_32_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refitP1_33, 93, 4, 7, by omega, by omega, refitP1_33_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP1_34, 90, 8, 9, by omega, by omega, refitP1_34_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb12 : b ≤ 12
    · refine ⟨refitP1_35, 89, 10, 12, by omega, by omega, refitP1_35_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb18 : b ≤ 18
    · refine ⟨refitP1_36, 89, 13, 18, by omega, by omega, refitP1_36_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb25 : b ≤ 25
    · refine ⟨refitP1_37, 89, 19, 25, by omega, by omega, refitP1_37_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb34 : b ≤ 34
    · refine ⟨refitP1_38, 89, 26, 34, by omega, by omega, refitP1_38_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb44 : b ≤ 44
    · refine ⟨refitP1_39, 89, 35, 44, by omega, by omega, refitP1_39_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb53 : b ≤ 53
    · refine ⟨refitP1_40, 89, 45, 53, by omega, by omega, refitP1_40_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb60 : b ≤ 60
    · refine ⟨refitP1_41, 89, 54, 60, by omega, by omega, refitP1_41_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb66 : b ≤ 66
    · refine ⟨refitP1_42, 89, 61, 66, by omega, by omega, refitP1_42_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb67 : b ≤ 67
    · refine ⟨refitP1_43, 89, 67, 67, by omega, by omega, refitP1_43_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb68 : b ≤ 68
    · refine ⟨refitP1_44, 89, 68, 68, by omega, by omega, refitP1_44_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_45, 89, 69, 70, by omega, by omega, refitP1_45_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refitP1_31, 89, 1, 17, by omega, by omega, refitP1_31_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb50 : b ≤ 50
    · refine ⟨refitP1_37, 89, 18, 50, by omega, by omega, refitP1_37_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_39, 89, 51, 70, by omega, by omega, refitP1_39_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb57 : b ≤ 57
    · refine ⟨refitP1_46, 89, 1, 57, by omega, by omega, refitP1_46_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_37, 89, 58, 70, by omega, by omega, refitP1_37_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP1_47, 89, 1, 70, by omega, by omega, refitP1_47_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_9_71 : schedule 2901 3349 9 71 85 41060000000000000 ⟨12013715652515594,17885184124426004,316750362873407⟩ 66975579001384400 9 refitP1_48 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP1_48_checked2901_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb3 : b ≤ 3
    · refine ⟨refitP1_32, 93, 1, 3, by omega, by omega, refitP1_32_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refitP1_49, 93, 4, 7, by omega, by omega, refitP1_49_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP1_50, 90, 8, 9, by omega, by omega, refitP1_50_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb13 : b ≤ 13
    · refine ⟨refitP1_51, 89, 10, 13, by omega, by omega, refitP1_51_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb20 : b ≤ 20
    · refine ⟨refitP1_52, 89, 14, 20, by omega, by omega, refitP1_52_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb27 : b ≤ 27
    · refine ⟨refitP1_53, 89, 21, 27, by omega, by omega, refitP1_53_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb31 : b ≤ 31
    · refine ⟨refitP1_54, 89, 28, 31, by omega, by omega, refitP1_54_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb39 : b ≤ 39
    · refine ⟨refitP1_55, 89, 32, 39, by omega, by omega, refitP1_55_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb48 : b ≤ 48
    · refine ⟨refitP1_56, 89, 40, 48, by omega, by omega, refitP1_56_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb60 : b ≤ 60
    · refine ⟨refitP1_57, 89, 49, 60, by omega, by omega, refitP1_57_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb66 : b ≤ 66
    · refine ⟨refitP1_58, 89, 61, 66, by omega, by omega, refitP1_58_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb74 : b ≤ 74
    · refine ⟨refitP1_59, 89, 67, 74, by omega, by omega, refitP1_59_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb78 : b ≤ 78
    · refine ⟨refitP1_60, 89, 75, 78, by omega, by omega, refitP1_60_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_61, 89, 79, 85, by omega, by omega, refitP1_61_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refitP1_48, 89, 1, 17, by omega, by omega, refitP1_48_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb46 : b ≤ 46
    · refine ⟨refitP1_62, 89, 18, 46, by omega, by omega, refitP1_62_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_56, 89, 47, 85, by omega, by omega, refitP1_56_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb53 : b ≤ 53
    · refine ⟨refitP1_63, 89, 1, 53, by omega, by omega, refitP1_63_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_54, 89, 54, 85, by omega, by omega, refitP1_54_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP1_64, 89, 1, 85, by omega, by omega, refitP1_64_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_9_86 : schedule 2901 3349 9 86 100 41060000000000000 ⟨12013715652515594,34172874876459944,123861672194068⟩ 51266554321388480 8 refitP1_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP1_1_checked2901_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb3 : b ≤ 3
    · refine ⟨refitP1_32, 93, 1, 3, by omega, by omega, refitP1_32_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP1_65, 91, 4, 8, by omega, by omega, refitP1_65_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb19 : b ≤ 19
    · refine ⟨refitP1_66, 89, 9, 19, by omega, by omega, refitP1_66_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb39 : b ≤ 39
    · refine ⟨refitP1_67, 89, 20, 39, by omega, by omega, refitP1_67_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb70 : b ≤ 70
    · refine ⟨refitP1_68, 89, 40, 70, by omega, by omega, refitP1_68_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb88 : b ≤ 88
    · refine ⟨refitP1_69, 89, 71, 88, by omega, by omega, refitP1_69_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_70, 89, 89, 100, by omega, by omega, refitP1_70_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb31 : b ≤ 31
    · refine ⟨refitP1_71, 89, 1, 31, by omega, by omega, refitP1_71_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_72, 89, 32, 100, by omega, by omega, refitP1_72_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb83 : b ≤ 83
    · refine ⟨refitP1_73, 89, 1, 83, by omega, by omega, refitP1_73_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_67, 89, 84, 100, by omega, by omega, refitP1_67_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP1_74, 89, 1, 100, by omega, by omega, refitP1_74_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_9_101 : schedule 2901 3349 9 101 130 41060000000000000 ⟨10571936876456772,12333854654783080,360001712805822⟩ 61141466424362264 7 refitP1_75 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP1_75_checked2901_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP1_76, 95, 1, 2, by omega, by omega, refitP1_76_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb3 : b ≤ 3
    · refine ⟨refitP1_77, 95, 3, 3, by omega, by omega, refitP1_77_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refitP1_78, 90, 4, 7, by omega, by omega, refitP1_78_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP1_79, 89, 8, 8, by omega, by omega, refitP1_79_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb11 : b ≤ 11
    · refine ⟨refitP1_80, 89, 9, 11, by omega, by omega, refitP1_80_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb15 : b ≤ 15
    · refine ⟨refitP1_81, 89, 12, 15, by omega, by omega, refitP1_81_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb21 : b ≤ 21
    · refine ⟨refitP1_82, 89, 16, 21, by omega, by omega, refitP1_82_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb30 : b ≤ 30
    · refine ⟨refitP1_83, 89, 22, 30, by omega, by omega, refitP1_83_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb45 : b ≤ 45
    · refine ⟨refitP1_84, 89, 31, 45, by omega, by omega, refitP1_84_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb61 : b ≤ 61
    · refine ⟨refitP1_85, 89, 46, 61, by omega, by omega, refitP1_85_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb80 : b ≤ 80
    · refine ⟨refitP1_86, 89, 62, 80, by omega, by omega, refitP1_86_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb101 : b ≤ 101
    · refine ⟨refitP1_70, 89, 81, 101, by omega, by omega, refitP1_70_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_87, 89, 102, 130, by omega, by omega, refitP1_87_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb13 : b ≤ 13
    · refine ⟨refitP1_75, 89, 1, 13, by omega, by omega, refitP1_75_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb35 : b ≤ 35
    · refine ⟨refitP1_88, 89, 14, 35, by omega, by omega, refitP1_88_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb89 : b ≤ 89
    · refine ⟨refitP1_89, 89, 36, 89, by omega, by omega, refitP1_89_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_86, 89, 90, 130, by omega, by omega, refitP1_86_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb47 : b ≤ 47
    · refine ⟨refitP1_90, 89, 1, 47, by omega, by omega, refitP1_90_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_85, 89, 48, 130, by omega, by omega, refitP1_85_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb93 : b ≤ 93
    · refine ⟨refitP1_91, 89, 1, 93, by omega, by omega, refitP1_91_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_85, 89, 94, 130, by omega, by omega, refitP1_85_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_9_131 : schedule 2901 3349 9 131 190 41060000000000000 ⟨7793446663799481,13571042958704634,344330702057740⟩ 43387677670858232 5 refitP1_92 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP1_92_checked2901_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP1_93, 93, 1, 2, by omega, by omega, refitP1_93_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb4 : b ≤ 4
    · refine ⟨refitP1_94, 93, 3, 4, by omega, by omega, refitP1_94_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb5 : b ≤ 5
    · refine ⟨refitP1_95, 90, 5, 5, by omega, by omega, refitP1_95_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb6 : b ≤ 6
    · refine ⟨refitP1_96, 89, 6, 6, by omega, by omega, refitP1_96_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refitP1_97, 89, 7, 7, by omega, by omega, refitP1_97_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP1_98, 89, 8, 8, by omega, by omega, refitP1_98_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb10 : b ≤ 10
    · refine ⟨refitP1_99, 89, 9, 10, by omega, by omega, refitP1_99_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb14 : b ≤ 14
    · refine ⟨refitP1_100, 89, 11, 14, by omega, by omega, refitP1_100_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb22 : b ≤ 22
    · refine ⟨refitP1_101, 89, 15, 22, by omega, by omega, refitP1_101_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb35 : b ≤ 35
    · refine ⟨refitP1_102, 89, 23, 35, by omega, by omega, refitP1_102_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb55 : b ≤ 55
    · refine ⟨refitP1_103, 89, 36, 55, by omega, by omega, refitP1_103_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb80 : b ≤ 80
    · refine ⟨refitP1_104, 89, 56, 80, by omega, by omega, refitP1_104_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb111 : b ≤ 111
    · refine ⟨refitP1_105, 89, 81, 111, by omega, by omega, refitP1_105_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_106, 89, 112, 190, by omega, by omega, refitP1_106_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb15 : b ≤ 15
    · refine ⟨refitP1_92, 89, 1, 15, by omega, by omega, refitP1_92_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb43 : b ≤ 43
    · refine ⟨refitP1_101, 89, 16, 43, by omega, by omega, refitP1_101_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb106 : b ≤ 106
    · refine ⟨refitP1_103, 89, 44, 106, by omega, by omega, refitP1_103_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_105, 89, 107, 190, by omega, by omega, refitP1_105_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb48 : b ≤ 48
    · refine ⟨refitP1_107, 89, 1, 48, by omega, by omega, refitP1_107_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb153 : b ≤ 153
    · refine ⟨refitP1_103, 89, 49, 153, by omega, by omega, refitP1_103_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_104, 89, 154, 190, by omega, by omega, refitP1_104_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb101 : b ≤ 101
    · refine ⟨refitP1_108, 89, 1, 101, by omega, by omega, refitP1_108_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_103, 89, 102, 190, by omega, by omega, refitP1_103_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_9_191 : schedule 2901 3349 9 191 300 41060000000000000 ⟨5698587198622629,12099615308049021,348107940752984⟩ 26672656465157940 9 refitP1_109 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP1_109_checked2901_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP1_110, 91, 1, 2, by omega, by omega, refitP1_110_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb4 : b ≤ 4
    · refine ⟨refitP1_111, 91, 3, 4, by omega, by omega, refitP1_111_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP1_112, 89, 5, 9, by omega, by omega, refitP1_112_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb14 : b ≤ 14
    · refine ⟨refitP1_113, 89, 10, 14, by omega, by omega, refitP1_113_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb19 : b ≤ 19
    · refine ⟨refitP1_114, 89, 15, 19, by omega, by omega, refitP1_114_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb29 : b ≤ 29
    · refine ⟨refitP1_115, 89, 20, 29, by omega, by omega, refitP1_115_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb45 : b ≤ 45
    · refine ⟨refitP1_116, 89, 30, 45, by omega, by omega, refitP1_116_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb68 : b ≤ 68
    · refine ⟨refitP1_117, 89, 46, 68, by omega, by omega, refitP1_117_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb94 : b ≤ 94
    · refine ⟨refitP1_118, 89, 69, 94, by omega, by omega, refitP1_118_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb164 : b ≤ 164
    · refine ⟨refitP1_119, 89, 95, 164, by omega, by omega, refitP1_119_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_120, 89, 165, 300, by omega, by omega, refitP1_120_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refitP1_109, 89, 1, 17, by omega, by omega, refitP1_109_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb55 : b ≤ 55
    · refine ⟨refitP1_121, 89, 18, 55, by omega, by omega, refitP1_121_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb134 : b ≤ 134
    · refine ⟨refitP1_122, 89, 56, 134, by omega, by omega, refitP1_122_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb297 : b ≤ 297
    · refine ⟨refitP1_119, 89, 135, 297, by omega, by omega, refitP1_119_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_120, 89, 298, 300, by omega, by omega, refitP1_120_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb50 : b ≤ 50
    · refine ⟨refitP1_123, 89, 1, 50, by omega, by omega, refitP1_123_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb184 : b ≤ 184
    · refine ⟨refitP1_117, 89, 51, 184, by omega, by omega, refitP1_117_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_119, 89, 185, 300, by omega, by omega, refitP1_119_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb94 : b ≤ 94
    · refine ⟨refitP1_124, 89, 1, 94, by omega, by omega, refitP1_124_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_118, 89, 95, 300, by omega, by omega, refitP1_118_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_9_301 : schedule 2901 3349 9 301 398 41060000000000000 ⟨3881503143163636,15075794744200859,357909513987249⟩ 16857113815029174 12 refitP1_125 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP1_125_checked2901_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP1_126, 90, 1, 2, by omega, by omega, refitP1_126_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb4 : b ≤ 4
    · refine ⟨refitP1_127, 90, 3, 4, by omega, by omega, refitP1_127_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb12 : b ≤ 12
    · refine ⟨refitP1_128, 89, 5, 12, by omega, by omega, refitP1_128_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb22 : b ≤ 22
    · refine ⟨refitP1_129, 89, 13, 22, by omega, by omega, refitP1_129_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb45 : b ≤ 45
    · refine ⟨refitP1_130, 89, 23, 45, by omega, by omega, refitP1_130_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb76 : b ≤ 76
    · refine ⟨refitP1_117, 89, 46, 76, by omega, by omega, refitP1_117_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb197 : b ≤ 197
    · refine ⟨refitP1_131, 89, 77, 197, by omega, by omega, refitP1_131_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_120, 89, 198, 398, by omega, by omega, refitP1_120_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb26 : b ≤ 26
    · refine ⟨refitP1_125, 89, 1, 26, by omega, by omega, refitP1_125_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb97 : b ≤ 97
    · refine ⟨refitP1_132, 89, 27, 97, by omega, by omega, refitP1_132_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb350 : b ≤ 350
    · refine ⟨refitP1_131, 89, 98, 350, by omega, by omega, refitP1_131_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_120, 89, 351, 398, by omega, by omega, refitP1_120_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb76 : b ≤ 76
    · refine ⟨refitP1_133, 89, 1, 76, by omega, by omega, refitP1_133_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_131, 89, 77, 398, by omega, by omega, refitP1_131_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb124 : b ≤ 124
    · refine ⟨refitP1_134, 89, 1, 124, by omega, by omega, refitP1_134_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP1_131, 89, 125, 398, by omega, by omega, refitP1_131_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem projected2901_9 {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179050 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : 2901 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3349)
    (hp : Triad p 9 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 41060000000000000 := by
  by_cases b60 : a ≤ 60
  · by_cases hsection42 : a ≤ 42
    · exact schedule_count hlo hhi hl hh proof2901_9_1_1_42 hp ha hp0 (by omega) (by omega) hs hz
    · exact schedule_count hlo hhi hl hh proof2901_9_1 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b70 : a ≤ 70
  · exact schedule_count hlo hhi hl hh proof2901_9_61 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b85 : a ≤ 85
  · exact schedule_count hlo hhi hl hh proof2901_9_71 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b100 : a ≤ 100
  · exact schedule_count hlo hhi hl hh proof2901_9_86 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b130 : a ≤ 130
  · exact schedule_count hlo hhi hl hh proof2901_9_101 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b190 : a ≤ 190
  · exact schedule_count hlo hhi hl hh proof2901_9_131 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b300 : a ≤ 300
  · exact schedule_count hlo hhi hl hh proof2901_9_191 hp ha hp0 (by omega) (by omega) hs hz
  · exact schedule_count hlo hhi hl hh proof2901_9_301 hp ha hp0 (by omega) (by omega) hs hz

end Koala7039.Projection.Cases

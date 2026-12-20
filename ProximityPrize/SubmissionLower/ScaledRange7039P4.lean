import ProximityPrize.SubmissionLower.ScaledFund7039
import ProximityPrize.SubmissionLower.ScaledRange7039P4Refit7040RowsBundle000
import ProximityPrize.SubmissionLower.ScaledRange7039P4Refit7040RowsBundle001

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

theorem proof3001_9_1 : schedule 3001 3349 9 1 60 39820000000000000 ⟨11574314105499674,30503647483031524,250922302353909⟩ 61414808701124496 8 refitP4_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP4_1_checked3001_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb4 : b ≤ 4
    · refine ⟨refitP4_2, 92, 1, 4, by omega, by omega, refitP4_2_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb6 : b ≤ 6
    · refine ⟨refitP4_3, 93, 5, 6, by omega, by omega, refitP4_3_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP4_4, 91, 7, 8, by omega, by omega, refitP4_4_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP4_5, 89, 9, 9, by omega, by omega, refitP4_5_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb11 : b ≤ 11
    · refine ⟨refitP4_6, 89, 10, 11, by omega, by omega, refitP4_6_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb14 : b ≤ 14
    · refine ⟨refitP4_7, 89, 12, 14, by omega, by omega, refitP4_7_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb20 : b ≤ 20
    · refine ⟨refitP4_8, 89, 15, 20, by omega, by omega, refitP4_8_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb28 : b ≤ 28
    · refine ⟨refitP4_9, 89, 21, 28, by omega, by omega, refitP4_9_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb32 : b ≤ 32
    · refine ⟨refitP4_10, 89, 29, 32, by omega, by omega, refitP4_10_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb41 : b ≤ 41
    · refine ⟨refitP4_11, 89, 33, 41, by omega, by omega, refitP4_11_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb52 : b ≤ 52
    · refine ⟨refitP4_12, 89, 42, 52, by omega, by omega, refitP4_12_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP4_13, 89, 53, 60, by omega, by omega, refitP4_13_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb15 : b ≤ 15
    · refine ⟨refitP4_1, 89, 1, 15, by omega, by omega, refitP4_1_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb42 : b ≤ 42
    · refine ⟨refitP4_14, 89, 16, 42, by omega, by omega, refitP4_14_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP4_10, 89, 43, 60, by omega, by omega, refitP4_10_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb50 : b ≤ 50
    · refine ⟨refitP4_15, 89, 1, 50, by omega, by omega, refitP4_15_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP4_14, 89, 51, 60, by omega, by omega, refitP4_14_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP4_16, 89, 1, 60, by omega, by omega, refitP4_16_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3001_9_61 : schedule 3001 3349 9 61 70 39820000000000000 ⟨11574314105499674,17187676123723272,330983793320556⟩ 62795115675470976 8 refitP4_17 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP4_17_checked3001_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb3 : b ≤ 3
    · refine ⟨refitP4_2, 92, 1, 3, by omega, by omega, refitP4_2_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb6 : b ≤ 6
    · refine ⟨refitP4_18, 93, 4, 6, by omega, by omega, refitP4_18_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP4_19, 90, 7, 8, by omega, by omega, refitP4_19_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb10 : b ≤ 10
    · refine ⟨refitP4_20, 89, 9, 10, by omega, by omega, refitP4_20_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb14 : b ≤ 14
    · refine ⟨refitP4_21, 89, 11, 14, by omega, by omega, refitP4_21_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb20 : b ≤ 20
    · refine ⟨refitP4_22, 89, 15, 20, by omega, by omega, refitP4_22_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb28 : b ≤ 28
    · refine ⟨refitP4_23, 89, 21, 28, by omega, by omega, refitP4_23_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb30 : b ≤ 30
    · refine ⟨refitP4_24, 89, 29, 30, by omega, by omega, refitP4_24_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb38 : b ≤ 38
    · refine ⟨refitP4_25, 89, 31, 38, by omega, by omega, refitP4_25_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb47 : b ≤ 47
    · refine ⟨refitP4_26, 89, 39, 47, by omega, by omega, refitP4_26_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb54 : b ≤ 54
    · refine ⟨refitP4_27, 89, 48, 54, by omega, by omega, refitP4_27_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb60 : b ≤ 60
    · refine ⟨refitP4_28, 89, 55, 60, by omega, by omega, refitP4_28_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb63 : b ≤ 63
    · refine ⟨refitP4_29, 89, 61, 63, by omega, by omega, refitP4_29_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb65 : b ≤ 65
    · refine ⟨refitP4_30, 89, 64, 65, by omega, by omega, refitP4_30_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP4_31, 89, 66, 70, by omega, by omega, refitP4_31_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb15 : b ≤ 15
    · refine ⟨refitP4_17, 89, 1, 15, by omega, by omega, refitP4_17_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb44 : b ≤ 44
    · refine ⟨refitP4_32, 89, 16, 44, by omega, by omega, refitP4_32_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP4_25, 89, 45, 70, by omega, by omega, refitP4_25_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb54 : b ≤ 54
    · refine ⟨refitP4_33, 89, 1, 54, by omega, by omega, refitP4_33_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP4_23, 89, 55, 70, by omega, by omega, refitP4_23_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP4_34, 89, 1, 70, by omega, by omega, refitP4_34_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3001_9_71 : schedule 3001 3349 9 71 85 39820000000000000 ⟨11574314105499674,29586108553942354,365614668490058⟩ 50292790619743408 8 refitP4_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP4_1_checked3001_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb3 : b ≤ 3
    · refine ⟨refitP4_2, 92, 1, 3, by omega, by omega, refitP4_2_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb6 : b ≤ 6
    · refine ⟨refitP4_35, 93, 4, 6, by omega, by omega, refitP4_35_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP4_36, 90, 7, 8, by omega, by omega, refitP4_36_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb17 : b ≤ 17
    · refine ⟨refitP4_37, 89, 9, 17, by omega, by omega, refitP4_37_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb34 : b ≤ 34
    · refine ⟨refitP4_38, 89, 18, 34, by omega, by omega, refitP4_38_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb72 : b ≤ 72
    · refine ⟨refitP4_39, 89, 35, 72, by omega, by omega, refitP4_39_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP4_40, 89, 73, 85, by omega, by omega, refitP4_40_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb29 : b ≤ 29
    · refine ⟨refitP4_41, 89, 1, 29, by omega, by omega, refitP4_41_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP4_42, 89, 30, 85, by omega, by omega, refitP4_42_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP4_43, 89, 1, 85, by omega, by omega, refitP4_43_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP4_44, 89, 1, 85, by omega, by omega, refitP4_44_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3001_9_86 : schedule 3001 3349 9 86 100 39820000000000000 ⟨11574314105499674,31267758789007188,155408389106952⟩ 49241759222827872 8 refitP4_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP4_1_checked3001_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb3 : b ≤ 3
    · refine ⟨refitP4_2, 92, 1, 3, by omega, by omega, refitP4_2_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP4_45, 91, 4, 8, by omega, by omega, refitP4_45_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb19 : b ≤ 19
    · refine ⟨refitP4_46, 89, 9, 19, by omega, by omega, refitP4_46_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb38 : b ≤ 38
    · refine ⟨refitP4_47, 89, 20, 38, by omega, by omega, refitP4_47_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb69 : b ≤ 69
    · refine ⟨refitP4_48, 89, 39, 69, by omega, by omega, refitP4_48_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP4_49, 89, 70, 100, by omega, by omega, refitP4_49_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb29 : b ≤ 29
    · refine ⟨refitP4_50, 89, 1, 29, by omega, by omega, refitP4_50_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP4_51, 89, 30, 100, by omega, by omega, refitP4_51_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb82 : b ≤ 82
    · refine ⟨refitP4_52, 89, 1, 82, by omega, by omega, refitP4_52_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP4_47, 89, 83, 100, by omega, by omega, refitP4_47_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP4_53, 89, 1, 100, by omega, by omega, refitP4_53_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3001_9_101 : schedule 3001 3349 9 101 130 39820000000000000 ⟨10551876275390076,28663578853489172,245418084390488⟩ 44964193397366616 7 refitP4_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP4_1_checked3001_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP4_54, 95, 1, 2, by omega, by omega, refitP4_54_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb3 : b ≤ 3
    · refine ⟨refitP4_55, 95, 3, 3, by omega, by omega, refitP4_55_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refitP4_56, 90, 4, 7, by omega, by omega, refitP4_56_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb16 : b ≤ 16
    · refine ⟨refitP4_57, 89, 8, 16, by omega, by omega, refitP4_57_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb38 : b ≤ 38
    · refine ⟨refitP4_58, 89, 17, 38, by omega, by omega, refitP4_58_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb82 : b ≤ 82
    · refine ⟨refitP4_59, 89, 39, 82, by omega, by omega, refitP4_59_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP4_60, 89, 83, 130, by omega, by omega, refitP4_60_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb27 : b ≤ 27
    · refine ⟨refitP4_61, 89, 1, 27, by omega, by omega, refitP4_61_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb126 : b ≤ 126
    · refine ⟨refitP4_62, 89, 28, 126, by omega, by omega, refitP4_62_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP4_59, 89, 127, 130, by omega, by omega, refitP4_59_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb85 : b ≤ 85
    · refine ⟨refitP4_63, 89, 1, 85, by omega, by omega, refitP4_63_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP4_59, 89, 86, 130, by omega, by omega, refitP4_59_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP4_64, 89, 1, 130, by omega, by omega, refitP4_64_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3001_9_131 : schedule 3001 3349 9 131 190 39820000000000000 ⟨8015359719116033,20192476209689760,306534286474878⟩ 33273201732130288 5 refitP4_65 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP4_65_checked3001_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP4_66, 92, 1, 2, by omega, by omega, refitP4_66_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb4 : b ≤ 4
    · refine ⟨refitP4_67, 93, 3, 4, by omega, by omega, refitP4_67_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb5 : b ≤ 5
    · refine ⟨refitP4_68, 90, 5, 5, by omega, by omega, refitP4_68_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP4_69, 89, 6, 8, by omega, by omega, refitP4_69_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb16 : b ≤ 16
    · refine ⟨refitP4_70, 89, 9, 16, by omega, by omega, refitP4_70_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb36 : b ≤ 36
    · refine ⟨refitP4_71, 89, 17, 36, by omega, by omega, refitP4_71_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb67 : b ≤ 67
    · refine ⟨refitP4_72, 89, 37, 67, by omega, by omega, refitP4_72_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb124 : b ≤ 124
    · refine ⟨refitP4_73, 89, 68, 124, by omega, by omega, refitP4_73_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP4_74, 89, 125, 190, by omega, by omega, refitP4_74_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb26 : b ≤ 26
    · refine ⟨refitP4_75, 89, 1, 26, by omega, by omega, refitP4_75_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb101 : b ≤ 101
    · refine ⟨refitP4_76, 89, 27, 101, by omega, by omega, refitP4_76_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP4_73, 89, 102, 190, by omega, by omega, refitP4_73_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb83 : b ≤ 83
    · refine ⟨refitP4_77, 89, 1, 83, by omega, by omega, refitP4_77_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP4_73, 89, 84, 190, by omega, by omega, refitP4_73_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb148 : b ≤ 148
    · refine ⟨refitP4_78, 89, 1, 148, by omega, by omega, refitP4_78_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP4_72, 89, 149, 190, by omega, by omega, refitP4_72_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3001_9_191 : schedule 3001 3349 9 191 300 39820000000000000 ⟨5474948256363458,18095795902023928,326498920400202⟩ 21935251464957916 9 refitP4_79 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP4_79_checked3001_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP4_80, 91, 1, 2, by omega, by omega, refitP4_80_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb4 : b ≤ 4
    · refine ⟨refitP4_81, 91, 3, 4, by omega, by omega, refitP4_81_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP4_82, 89, 5, 9, by omega, by omega, refitP4_82_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb19 : b ≤ 19
    · refine ⟨refitP4_83, 89, 10, 19, by omega, by omega, refitP4_83_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb44 : b ≤ 44
    · refine ⟨refitP4_84, 89, 20, 44, by omega, by omega, refitP4_84_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb85 : b ≤ 85
    · refine ⟨refitP4_85, 89, 45, 85, by omega, by omega, refitP4_85_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb185 : b ≤ 185
    · refine ⟨refitP4_86, 89, 86, 185, by omega, by omega, refitP4_86_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP4_87, 89, 186, 300, by omega, by omega, refitP4_87_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb31 : b ≤ 31
    · refine ⟨refitP4_88, 89, 1, 31, by omega, by omega, refitP4_88_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb114 : b ≤ 114
    · refine ⟨refitP4_89, 89, 32, 114, by omega, by omega, refitP4_89_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP4_86, 89, 115, 300, by omega, by omega, refitP4_86_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb85 : b ≤ 85
    · refine ⟨refitP4_90, 89, 1, 85, by omega, by omega, refitP4_90_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP4_86, 89, 86, 300, by omega, by omega, refitP4_86_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb143 : b ≤ 143
    · refine ⟨refitP4_91, 89, 1, 143, by omega, by omega, refitP4_91_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP4_86, 89, 144, 300, by omega, by omega, refitP4_86_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3001_9_301 : schedule 3001 3349 9 301 398 39820000000000000 ⟨3674375848145844,13258296048885380,361212181163667⟩ 18744223723355616 12 refitP4_92 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP4_92_checked3001_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP4_93, 90, 1, 2, by omega, by omega, refitP4_93_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb4 : b ≤ 4
    · refine ⟨refitP4_94, 90, 3, 4, by omega, by omega, refitP4_94_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb12 : b ≤ 12
    · refine ⟨refitP4_95, 89, 5, 12, by omega, by omega, refitP4_95_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb23 : b ≤ 23
    · refine ⟨refitP4_96, 89, 13, 23, by omega, by omega, refitP4_96_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb45 : b ≤ 45
    · refine ⟨refitP4_97, 89, 24, 45, by omega, by omega, refitP4_97_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb69 : b ≤ 69
    · refine ⟨refitP4_85, 89, 46, 69, by omega, by omega, refitP4_85_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb183 : b ≤ 183
    · refine ⟨refitP4_98, 89, 70, 183, by omega, by omega, refitP4_98_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP4_87, 89, 184, 398, by omega, by omega, refitP4_87_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb25 : b ≤ 25
    · refine ⟨refitP4_92, 89, 1, 25, by omega, by omega, refitP4_92_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb89 : b ≤ 89
    · refine ⟨refitP4_99, 89, 26, 89, by omega, by omega, refitP4_99_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb325 : b ≤ 325
    · refine ⟨refitP4_98, 89, 90, 325, by omega, by omega, refitP4_98_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP4_87, 89, 326, 398, by omega, by omega, refitP4_87_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb88 : b ≤ 88
    · refine ⟨refitP4_100, 89, 1, 88, by omega, by omega, refitP4_100_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP4_98, 89, 89, 398, by omega, by omega, refitP4_98_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb115 : b ≤ 115
    · refine ⟨refitP4_101, 89, 1, 115, by omega, by omega, refitP4_101_checked3001_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP4_98, 89, 116, 398, by omega, by omega, refitP4_98_checked3001_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem projected3001_9 {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179050 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : 3001 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3349)
    (hp : Triad p 9 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 39820000000000000 := by
  by_cases b60 : a ≤ 60
  · exact schedule_count hlo hhi hl hh proof3001_9_1 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b70 : a ≤ 70
  · exact schedule_count hlo hhi hl hh proof3001_9_61 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b85 : a ≤ 85
  · exact schedule_count hlo hhi hl hh proof3001_9_71 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b100 : a ≤ 100
  · exact schedule_count hlo hhi hl hh proof3001_9_86 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b130 : a ≤ 130
  · exact schedule_count hlo hhi hl hh proof3001_9_101 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b190 : a ≤ 190
  · exact schedule_count hlo hhi hl hh proof3001_9_131 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b300 : a ≤ 300
  · exact schedule_count hlo hhi hl hh proof3001_9_191 hp ha hp0 (by omega) (by omega) hs hz
  · exact schedule_count hlo hhi hl hh proof3001_9_301 hp ha hp0 (by omega) (by omega) hs hz

end Koala7039.Projection.Cases

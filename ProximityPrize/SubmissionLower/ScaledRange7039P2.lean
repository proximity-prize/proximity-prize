import ProximityPrize.SubmissionLower.ScaledFund7039
import ProximityPrize.SubmissionLower.ScaledRange7039P2Refit7040RowsBundle000
import ProximityPrize.SubmissionLower.ScaledRange7039P2Refit7040RowsBundle001
import ProximityPrize.SubmissionLower.ScaledRange7039P2Refit7040RowsBundle002

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

theorem proof2901_8_1_1_46 : schedule 2901 3349 8 1 46 37090000000000000 ⟨11884695375788178,30115584093539600,263624102282157⟩ 59864814637187456 8 refitP2_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP2_1_checked2901_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb4 : b ≤ 4
    · refine ⟨refitP2_2, 92, 1, 4, by omega, by omega, refitP2_2_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refitP2_3, 92, 5, 7, by omega, by omega, refitP2_3_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP2_4, 92, 8, 8, by omega, by omega, refitP2_4_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb10 : b ≤ 10
    · refine ⟨refitP2_5, 89, 9, 10, by omega, by omega, refitP2_5_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb13 : b ≤ 13
    · refine ⟨refitP2_6, 89, 11, 13, by omega, by omega, refitP2_6_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb18 : b ≤ 18
    · refine ⟨refitP2_7, 89, 14, 18, by omega, by omega, refitP2_7_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb24 : b ≤ 24
    · refine ⟨refitP2_8, 89, 19, 24, by omega, by omega, refitP2_8_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb32 : b ≤ 32
    · refine ⟨refitP2_9, 89, 25, 32, by omega, by omega, refitP2_9_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb44 : b ≤ 44
    · refine ⟨refitP2_10, 89, 33, 44, by omega, by omega, refitP2_10_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_11, 89, 45, 46, by omega, by omega, refitP2_11_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb15 : b ≤ 15
    · refine ⟨refitP2_1, 89, 1, 15, by omega, by omega, refitP2_1_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb44 : b ≤ 44
    · refine ⟨refitP2_12, 89, 16, 44, by omega, by omega, refitP2_12_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_8, 89, 45, 46, by omega, by omega, refitP2_8_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP2_13, 89, 1, 46, by omega, by omega, refitP2_13_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP2_14, 89, 1, 46, by omega, by omega, refitP2_14_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_8_1 : schedule 2901 3349 8 47 60 37090000000000000 ⟨11884695375788178,31278935487125490,118205178083923⟩ 59283138940394528 8 refitP2_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP2_1_checked2901_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb4 : b ≤ 4
    · refine ⟨refitP2_2, 92, 1, 4, by omega, by omega, refitP2_2_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP2_15, 92, 5, 8, by omega, by omega, refitP2_15_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb11 : b ≤ 11
    · refine ⟨refitP2_16, 89, 9, 11, by omega, by omega, refitP2_16_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb16 : b ≤ 16
    · refine ⟨refitP2_17, 89, 12, 16, by omega, by omega, refitP2_17_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb27 : b ≤ 27
    · refine ⟨refitP2_18, 89, 17, 27, by omega, by omega, refitP2_18_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb40 : b ≤ 40
    · refine ⟨refitP2_19, 89, 28, 40, by omega, by omega, refitP2_19_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb49 : b ≤ 49
    · refine ⟨refitP2_20, 89, 41, 49, by omega, by omega, refitP2_20_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb57 : b ≤ 57
    · refine ⟨refitP2_21, 89, 50, 57, by omega, by omega, refitP2_21_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_22, 89, 58, 60, by omega, by omega, refitP2_22_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb15 : b ≤ 15
    · refine ⟨refitP2_1, 89, 1, 15, by omega, by omega, refitP2_1_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb47 : b ≤ 47
    · refine ⟨refitP2_23, 89, 16, 47, by omega, by omega, refitP2_23_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_19, 89, 48, 60, by omega, by omega, refitP2_19_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP2_24, 89, 1, 60, by omega, by omega, refitP2_24_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP2_25, 89, 1, 60, by omega, by omega, refitP2_25_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_8_61 : schedule 2901 3349 8 61 70 37090000000000000 ⟨11884695375788178,18533351533447663,300305983124919⟩ 59586177201973232 9 refitP2_26 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP2_26_checked2901_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb3 : b ≤ 3
    · refine ⟨refitP2_2, 92, 1, 3, by omega, by omega, refitP2_2_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refitP2_27, 92, 4, 7, by omega, by omega, refitP2_27_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP2_28, 89, 8, 9, by omega, by omega, refitP2_28_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb12 : b ≤ 12
    · refine ⟨refitP2_29, 89, 10, 12, by omega, by omega, refitP2_29_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb18 : b ≤ 18
    · refine ⟨refitP2_30, 89, 13, 18, by omega, by omega, refitP2_30_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb25 : b ≤ 25
    · refine ⟨refitP2_31, 89, 19, 25, by omega, by omega, refitP2_31_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb34 : b ≤ 34
    · refine ⟨refitP2_32, 89, 26, 34, by omega, by omega, refitP2_32_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb44 : b ≤ 44
    · refine ⟨refitP2_33, 89, 35, 44, by omega, by omega, refitP2_33_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb53 : b ≤ 53
    · refine ⟨refitP2_34, 89, 45, 53, by omega, by omega, refitP2_34_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb60 : b ≤ 60
    · refine ⟨refitP2_35, 89, 54, 60, by omega, by omega, refitP2_35_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb67 : b ≤ 67
    · refine ⟨refitP2_36, 89, 61, 67, by omega, by omega, refitP2_36_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb69 : b ≤ 69
    · refine ⟨refitP2_37, 89, 68, 69, by omega, by omega, refitP2_37_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_38, 89, 70, 70, by omega, by omega, refitP2_38_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refitP2_26, 89, 1, 17, by omega, by omega, refitP2_26_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb50 : b ≤ 50
    · refine ⟨refitP2_31, 89, 18, 50, by omega, by omega, refitP2_31_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_33, 89, 51, 70, by omega, by omega, refitP2_33_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb57 : b ≤ 57
    · refine ⟨refitP2_39, 89, 1, 57, by omega, by omega, refitP2_39_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_31, 89, 58, 70, by omega, by omega, refitP2_31_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP2_40, 89, 1, 70, by omega, by omega, refitP2_40_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_8_71 : schedule 2901 3349 8 71 85 37090000000000000 ⟨11884695375788178,16016359807254286,289784666050542⟩ 62134732879389752 9 refitP2_41 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP2_41_checked2901_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb3 : b ≤ 3
    · refine ⟨refitP2_2, 92, 1, 3, by omega, by omega, refitP2_2_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refitP2_42, 92, 4, 7, by omega, by omega, refitP2_42_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP2_43, 89, 8, 9, by omega, by omega, refitP2_43_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb13 : b ≤ 13
    · refine ⟨refitP2_44, 89, 10, 13, by omega, by omega, refitP2_44_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb20 : b ≤ 20
    · refine ⟨refitP2_45, 89, 14, 20, by omega, by omega, refitP2_45_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb27 : b ≤ 27
    · refine ⟨refitP2_46, 89, 21, 27, by omega, by omega, refitP2_46_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb31 : b ≤ 31
    · refine ⟨refitP2_47, 89, 28, 31, by omega, by omega, refitP2_47_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb39 : b ≤ 39
    · refine ⟨refitP2_48, 89, 32, 39, by omega, by omega, refitP2_48_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb47 : b ≤ 47
    · refine ⟨refitP2_49, 89, 40, 47, by omega, by omega, refitP2_49_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb60 : b ≤ 60
    · refine ⟨refitP2_50, 89, 48, 60, by omega, by omega, refitP2_50_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb66 : b ≤ 66
    · refine ⟨refitP2_51, 89, 61, 66, by omega, by omega, refitP2_51_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb73 : b ≤ 73
    · refine ⟨refitP2_52, 89, 67, 73, by omega, by omega, refitP2_52_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb76 : b ≤ 76
    · refine ⟨refitP2_53, 89, 74, 76, by omega, by omega, refitP2_53_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_54, 89, 77, 85, by omega, by omega, refitP2_54_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refitP2_41, 89, 1, 17, by omega, by omega, refitP2_41_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb46 : b ≤ 46
    · refine ⟨refitP2_55, 89, 18, 46, by omega, by omega, refitP2_55_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_49, 89, 47, 85, by omega, by omega, refitP2_49_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb52 : b ≤ 52
    · refine ⟨refitP2_56, 89, 1, 52, by omega, by omega, refitP2_56_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_47, 89, 53, 85, by omega, by omega, refitP2_47_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP2_57, 89, 1, 85, by omega, by omega, refitP2_57_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_8_86 : schedule 2901 3349 8 86 100 37090000000000000 ⟨11884695375788178,34821245814123625,76631905726761⟩ 43969305153491744 9 refitP2_58 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP2_58_checked2901_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb3 : b ≤ 3
    · refine ⟨refitP2_2, 92, 1, 3, by omega, by omega, refitP2_2_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP2_59, 90, 4, 9, by omega, by omega, refitP2_59_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb23 : b ≤ 23
    · refine ⟨refitP2_60, 89, 10, 23, by omega, by omega, refitP2_60_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb49 : b ≤ 49
    · refine ⟨refitP2_61, 89, 24, 49, by omega, by omega, refitP2_61_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb76 : b ≤ 76
    · refine ⟨refitP2_62, 89, 50, 76, by omega, by omega, refitP2_62_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_63, 89, 77, 100, by omega, by omega, refitP2_63_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb33 : b ≤ 33
    · refine ⟨refitP2_64, 89, 1, 33, by omega, by omega, refitP2_64_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_65, 89, 34, 100, by omega, by omega, refitP2_65_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb90 : b ≤ 90
    · refine ⟨refitP2_66, 89, 1, 90, by omega, by omega, refitP2_66_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_61, 89, 91, 100, by omega, by omega, refitP2_61_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP2_67, 89, 1, 100, by omega, by omega, refitP2_67_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_8_101 : schedule 2901 3349 8 101 130 37090000000000000 ⟨10460771528525902,10899882863461178,332217595651527⟩ 56197493621619040 7 refitP2_68 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP2_68_checked2901_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP2_69, 94, 1, 2, by omega, by omega, refitP2_69_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb3 : b ≤ 3
    · refine ⟨refitP2_70, 94, 3, 3, by omega, by omega, refitP2_70_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refitP2_71, 90, 4, 7, by omega, by omega, refitP2_71_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP2_72, 89, 8, 8, by omega, by omega, refitP2_72_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb11 : b ≤ 11
    · refine ⟨refitP2_73, 89, 9, 11, by omega, by omega, refitP2_73_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb15 : b ≤ 15
    · refine ⟨refitP2_74, 89, 12, 15, by omega, by omega, refitP2_74_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb21 : b ≤ 21
    · refine ⟨refitP2_75, 89, 16, 21, by omega, by omega, refitP2_75_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb30 : b ≤ 30
    · refine ⟨refitP2_76, 89, 22, 30, by omega, by omega, refitP2_76_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb45 : b ≤ 45
    · refine ⟨refitP2_77, 89, 31, 45, by omega, by omega, refitP2_77_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb60 : b ≤ 60
    · refine ⟨refitP2_78, 89, 46, 60, by omega, by omega, refitP2_78_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb80 : b ≤ 80
    · refine ⟨refitP2_79, 89, 61, 80, by omega, by omega, refitP2_79_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb101 : b ≤ 101
    · refine ⟨refitP2_63, 89, 81, 101, by omega, by omega, refitP2_63_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_80, 89, 102, 130, by omega, by omega, refitP2_80_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb13 : b ≤ 13
    · refine ⟨refitP2_68, 89, 1, 13, by omega, by omega, refitP2_68_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb34 : b ≤ 34
    · refine ⟨refitP2_81, 89, 14, 34, by omega, by omega, refitP2_81_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb89 : b ≤ 89
    · refine ⟨refitP2_82, 89, 35, 89, by omega, by omega, refitP2_82_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_79, 89, 90, 130, by omega, by omega, refitP2_79_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb47 : b ≤ 47
    · refine ⟨refitP2_83, 89, 1, 47, by omega, by omega, refitP2_83_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_78, 89, 48, 130, by omega, by omega, refitP2_78_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb93 : b ≤ 93
    · refine ⟨refitP2_84, 89, 1, 93, by omega, by omega, refitP2_84_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_78, 89, 94, 130, by omega, by omega, refitP2_78_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_8_131 : schedule 2901 3349 8 131 190 37090000000000000 ⟨7793446663799480,12060993446112631,321235037303769⟩ 40447209383659160 5 refitP2_85 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP2_85_checked2901_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP2_86, 93, 1, 2, by omega, by omega, refitP2_86_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb4 : b ≤ 4
    · refine ⟨refitP2_87, 92, 3, 4, by omega, by omega, refitP2_87_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb5 : b ≤ 5
    · refine ⟨refitP2_88, 89, 5, 5, by omega, by omega, refitP2_88_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb6 : b ≤ 6
    · refine ⟨refitP2_89, 89, 6, 6, by omega, by omega, refitP2_89_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refitP2_90, 89, 7, 7, by omega, by omega, refitP2_90_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP2_91, 89, 8, 8, by omega, by omega, refitP2_91_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb10 : b ≤ 10
    · refine ⟨refitP2_92, 89, 9, 10, by omega, by omega, refitP2_92_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb14 : b ≤ 14
    · refine ⟨refitP2_93, 89, 11, 14, by omega, by omega, refitP2_93_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb22 : b ≤ 22
    · refine ⟨refitP2_94, 89, 15, 22, by omega, by omega, refitP2_94_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb35 : b ≤ 35
    · refine ⟨refitP2_95, 89, 23, 35, by omega, by omega, refitP2_95_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb54 : b ≤ 54
    · refine ⟨refitP2_96, 89, 36, 54, by omega, by omega, refitP2_96_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb80 : b ≤ 80
    · refine ⟨refitP2_97, 89, 55, 80, by omega, by omega, refitP2_97_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb113 : b ≤ 113
    · refine ⟨refitP2_98, 89, 81, 113, by omega, by omega, refitP2_98_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_99, 89, 114, 190, by omega, by omega, refitP2_99_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb15 : b ≤ 15
    · refine ⟨refitP2_85, 89, 1, 15, by omega, by omega, refitP2_85_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb43 : b ≤ 43
    · refine ⟨refitP2_94, 89, 16, 43, by omega, by omega, refitP2_94_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb105 : b ≤ 105
    · refine ⟨refitP2_96, 89, 44, 105, by omega, by omega, refitP2_96_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_98, 89, 106, 190, by omega, by omega, refitP2_98_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb48 : b ≤ 48
    · refine ⟨refitP2_100, 89, 1, 48, by omega, by omega, refitP2_100_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb152 : b ≤ 152
    · refine ⟨refitP2_96, 89, 49, 152, by omega, by omega, refitP2_96_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_97, 89, 153, 190, by omega, by omega, refitP2_97_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb100 : b ≤ 100
    · refine ⟨refitP2_101, 89, 1, 100, by omega, by omega, refitP2_101_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_96, 89, 101, 190, by omega, by omega, refitP2_96_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_8_191 : schedule 2901 3349 8 191 300 37090000000000000 ⟨5636059486988870,11036016013705888,322789188265317⟩ 24347502524799972 9 refitP2_102 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP2_102_checked2901_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP2_103, 90, 1, 2, by omega, by omega, refitP2_103_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb4 : b ≤ 4
    · refine ⟨refitP2_104, 90, 3, 4, by omega, by omega, refitP2_104_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP2_105, 89, 5, 9, by omega, by omega, refitP2_105_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb14 : b ≤ 14
    · refine ⟨refitP2_106, 89, 10, 14, by omega, by omega, refitP2_106_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb19 : b ≤ 19
    · refine ⟨refitP2_107, 89, 15, 19, by omega, by omega, refitP2_107_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb29 : b ≤ 29
    · refine ⟨refitP2_108, 89, 20, 29, by omega, by omega, refitP2_108_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb44 : b ≤ 44
    · refine ⟨refitP2_109, 89, 30, 44, by omega, by omega, refitP2_109_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb68 : b ≤ 68
    · refine ⟨refitP2_110, 89, 45, 68, by omega, by omega, refitP2_110_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb95 : b ≤ 95
    · refine ⟨refitP2_111, 89, 69, 95, by omega, by omega, refitP2_111_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb162 : b ≤ 162
    · refine ⟨refitP2_112, 89, 96, 162, by omega, by omega, refitP2_112_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_113, 89, 163, 300, by omega, by omega, refitP2_113_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refitP2_102, 89, 1, 17, by omega, by omega, refitP2_102_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb55 : b ≤ 55
    · refine ⟨refitP2_114, 89, 18, 55, by omega, by omega, refitP2_114_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb134 : b ≤ 134
    · refine ⟨refitP2_115, 89, 56, 134, by omega, by omega, refitP2_115_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb293 : b ≤ 293
    · refine ⟨refitP2_112, 89, 135, 293, by omega, by omega, refitP2_112_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_113, 89, 294, 300, by omega, by omega, refitP2_113_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb50 : b ≤ 50
    · refine ⟨refitP2_116, 89, 1, 50, by omega, by omega, refitP2_116_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb185 : b ≤ 185
    · refine ⟨refitP2_110, 89, 51, 185, by omega, by omega, refitP2_110_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_112, 89, 186, 300, by omega, by omega, refitP2_112_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb95 : b ≤ 95
    · refine ⟨refitP2_117, 89, 1, 95, by omega, by omega, refitP2_117_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_111, 89, 96, 300, by omega, by omega, refitP2_111_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_8_301 : schedule 2901 3349 8 301 398 37090000000000000 ⟨3834257390114981,13784548234825111,332333594174777⟩ 15334674403550630 12 refitP2_118 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP2_118_checked2901_3349,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP2_119, 89, 1, 2, by omega, by omega, refitP2_119_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb4 : b ≤ 4
    · refine ⟨refitP2_120, 89, 3, 4, by omega, by omega, refitP2_120_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb12 : b ≤ 12
    · refine ⟨refitP2_121, 89, 5, 12, by omega, by omega, refitP2_121_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb22 : b ≤ 22
    · refine ⟨refitP2_122, 89, 13, 22, by omega, by omega, refitP2_122_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb44 : b ≤ 44
    · refine ⟨refitP2_123, 89, 23, 44, by omega, by omega, refitP2_123_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb76 : b ≤ 76
    · refine ⟨refitP2_110, 89, 45, 76, by omega, by omega, refitP2_110_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb193 : b ≤ 193
    · refine ⟨refitP2_124, 89, 77, 193, by omega, by omega, refitP2_124_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_113, 89, 194, 398, by omega, by omega, refitP2_113_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb26 : b ≤ 26
    · refine ⟨refitP2_118, 89, 1, 26, by omega, by omega, refitP2_118_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb95 : b ≤ 95
    · refine ⟨refitP2_125, 89, 27, 95, by omega, by omega, refitP2_125_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb345 : b ≤ 345
    · refine ⟨refitP2_124, 89, 96, 345, by omega, by omega, refitP2_124_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_113, 89, 346, 398, by omega, by omega, refitP2_113_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb75 : b ≤ 75
    · refine ⟨refitP2_126, 89, 1, 75, by omega, by omega, refitP2_126_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb281 : b ≤ 281
    · refine ⟨refitP2_111, 89, 76, 281, by omega, by omega, refitP2_111_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_124, 89, 282, 398, by omega, by omega, refitP2_124_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb124 : b ≤ 124
    · refine ⟨refitP2_127, 89, 1, 124, by omega, by omega, refitP2_127_checked2901_3349, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP2_124, 89, 125, 398, by omega, by omega, refitP2_124_checked2901_3349, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem projected2901_8 {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179050 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : 2901 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3349)
    (hp : Triad p 8 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 37090000000000000 := by
  by_cases b60 : a ≤ 60
  · by_cases hsection46 : a ≤ 46
    · exact schedule_count hlo hhi hl hh proof2901_8_1_1_46 hp ha hp0 (by omega) (by omega) hs hz
    · exact schedule_count hlo hhi hl hh proof2901_8_1 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b70 : a ≤ 70
  · exact schedule_count hlo hhi hl hh proof2901_8_61 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b85 : a ≤ 85
  · exact schedule_count hlo hhi hl hh proof2901_8_71 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b100 : a ≤ 100
  · exact schedule_count hlo hhi hl hh proof2901_8_86 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b130 : a ≤ 130
  · exact schedule_count hlo hhi hl hh proof2901_8_101 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b190 : a ≤ 190
  · exact schedule_count hlo hhi hl hh proof2901_8_131 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b300 : a ≤ 300
  · exact schedule_count hlo hhi hl hh proof2901_8_191 hp ha hp0 (by omega) (by omega) hs hz
  · exact schedule_count hlo hhi hl hh proof2901_8_301 hp ha hp0 (by omega) (by omega) hs hz

end Koala7039.Projection.Cases

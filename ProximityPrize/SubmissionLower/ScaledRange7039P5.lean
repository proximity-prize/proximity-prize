import ProximityPrize.SubmissionLower.ScaledFund7039
import ProximityPrize.SubmissionLower.ScaledRange7039P5Refit7040Rows1
import ProximityPrize.SubmissionLower.ScaledRange7039P5Refit7040Rows10
import ProximityPrize.SubmissionLower.ScaledRange7039P5Refit7040Rows11
import ProximityPrize.SubmissionLower.ScaledRange7039P5Refit7040Rows12
import ProximityPrize.SubmissionLower.ScaledRange7039P5Refit7040Rows2
import ProximityPrize.SubmissionLower.ScaledRange7039P5Refit7040Rows3
import ProximityPrize.SubmissionLower.ScaledRange7039P5Refit7040Rows4
import ProximityPrize.SubmissionLower.ScaledRange7039P5Refit7040Rows5
import ProximityPrize.SubmissionLower.ScaledRange7039P5Refit7040Rows6
import ProximityPrize.SubmissionLower.ScaledRange7039P5Refit7040Rows7
import ProximityPrize.SubmissionLower.ScaledRange7039P5Refit7040Rows8
import ProximityPrize.SubmissionLower.ScaledRange7039P5Refit7040Rows9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

theorem proof2601_8_1 : schedule 2601 2900 8 1 60 44500000000000000 ⟨13210220760554432,39638485723203300,309146796537724⟩ 61686679227373944 9 refitP5_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP5_1_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb4 : b ≤ 4
    · refine ⟨refitP5_2, 93, 1, 4, by omega, by omega, refitP5_2_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP5_3, 92, 5, 8, by omega, by omega, refitP5_3_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP5_4, 92, 9, 9, by omega, by omega, refitP5_4_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb13 : b ≤ 13
    · refine ⟨refitP5_5, 89, 10, 13, by omega, by omega, refitP5_5_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb20 : b ≤ 20
    · refine ⟨refitP5_6, 89, 14, 20, by omega, by omega, refitP5_6_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb30 : b ≤ 30
    · refine ⟨refitP5_7, 89, 21, 30, by omega, by omega, refitP5_7_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb41 : b ≤ 41
    · refine ⟨refitP5_8, 89, 31, 41, by omega, by omega, refitP5_8_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb45 : b ≤ 45
    · refine ⟨refitP5_9, 89, 42, 45, by omega, by omega, refitP5_9_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb46 : b ≤ 46
    · refine ⟨refitP5_10, 89, 46, 46, by omega, by omega, refitP5_10_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb58 : b ≤ 58
    · refine ⟨refitP5_11, 89, 47, 58, by omega, by omega, refitP5_11_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_12, 89, 59, 60, by omega, by omega, refitP5_12_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refitP5_1, 89, 1, 17, by omega, by omega, refitP5_1_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb52 : b ≤ 52
    · refine ⟨refitP5_13, 89, 18, 52, by omega, by omega, refitP5_13_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_7, 89, 53, 60, by omega, by omega, refitP5_7_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb54 : b ≤ 54
    · refine ⟨refitP5_14, 89, 1, 54, by omega, by omega, refitP5_14_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_6, 89, 55, 60, by omega, by omega, refitP5_6_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP5_15, 89, 1, 60, by omega, by omega, refitP5_15_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_8_61 : schedule 2601 2900 8 61 70 44500000000000000 ⟨13210220760554432,38514126236124708,434075628435345⟩ 62311323386862040 9 refitP5_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP5_1_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb4 : b ≤ 4
    · refine ⟨refitP5_2, 93, 1, 4, by omega, by omega, refitP5_2_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP5_3, 92, 5, 8, by omega, by omega, refitP5_3_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP5_4, 92, 9, 9, by omega, by omega, refitP5_4_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb14 : b ≤ 14
    · refine ⟨refitP5_5, 89, 10, 14, by omega, by omega, refitP5_5_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb22 : b ≤ 22
    · refine ⟨refitP5_16, 89, 15, 22, by omega, by omega, refitP5_16_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb33 : b ≤ 33
    · refine ⟨refitP5_17, 89, 23, 33, by omega, by omega, refitP5_17_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb45 : b ≤ 45
    · refine ⟨refitP5_18, 89, 34, 45, by omega, by omega, refitP5_18_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb51 : b ≤ 51
    · refine ⟨refitP5_10, 89, 46, 51, by omega, by omega, refitP5_10_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb68 : b ≤ 68
    · refine ⟨refitP5_12, 89, 52, 68, by omega, by omega, refitP5_12_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_19, 89, 69, 70, by omega, by omega, refitP5_19_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refitP5_1, 89, 1, 17, by omega, by omega, refitP5_1_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb54 : b ≤ 54
    · refine ⟨refitP5_13, 89, 18, 54, by omega, by omega, refitP5_13_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_9, 89, 55, 70, by omega, by omega, refitP5_9_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb56 : b ≤ 56
    · refine ⟨refitP5_14, 89, 1, 56, by omega, by omega, refitP5_14_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_13, 89, 57, 70, by omega, by omega, refitP5_13_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP5_20, 89, 1, 70, by omega, by omega, refitP5_20_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_8_71 : schedule 2601 2900 8 71 85 44500000000000000 ⟨13210220760554432,38220983073051536,466647090999034⟩ 49147482364597864 9 refitP5_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP5_1_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb3 : b ≤ 3
    · refine ⟨refitP5_2, 93, 1, 3, by omega, by omega, refitP5_2_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refitP5_21, 92, 4, 7, by omega, by omega, refitP5_21_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP5_22, 91, 8, 9, by omega, by omega, refitP5_22_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb14 : b ≤ 14
    · refine ⟨refitP5_5, 89, 10, 14, by omega, by omega, refitP5_5_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb22 : b ≤ 22
    · refine ⟨refitP5_16, 89, 15, 22, by omega, by omega, refitP5_16_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb33 : b ≤ 33
    · refine ⟨refitP5_17, 89, 23, 33, by omega, by omega, refitP5_17_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb67 : b ≤ 67
    · refine ⟨refitP5_23, 89, 34, 67, by omega, by omega, refitP5_23_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb73 : b ≤ 73
    · refine ⟨refitP5_19, 89, 68, 73, by omega, by omega, refitP5_19_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_24, 89, 74, 85, by omega, by omega, refitP5_24_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refitP5_1, 89, 1, 17, by omega, by omega, refitP5_1_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb55 : b ≤ 55
    · refine ⟨refitP5_13, 89, 18, 55, by omega, by omega, refitP5_13_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_8, 89, 56, 85, by omega, by omega, refitP5_8_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb56 : b ≤ 56
    · refine ⟨refitP5_14, 89, 1, 56, by omega, by omega, refitP5_14_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_7, 89, 57, 85, by omega, by omega, refitP5_7_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP5_25, 89, 1, 85, by omega, by omega, refitP5_25_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_8_86 : schedule 2601 2900 8 86 100 44500000000000000 ⟨13210220760554432,41040769619666941,153337474708429⟩ 47267624666854232 9 refitP5_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP5_1_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb3 : b ≤ 3
    · refine ⟨refitP5_2, 93, 1, 3, by omega, by omega, refitP5_2_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP5_26, 91, 4, 9, by omega, by omega, refitP5_26_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb13 : b ≤ 13
    · refine ⟨refitP5_5, 89, 10, 13, by omega, by omega, refitP5_5_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb19 : b ≤ 19
    · refine ⟨refitP5_6, 89, 14, 19, by omega, by omega, refitP5_6_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb33 : b ≤ 33
    · refine ⟨refitP5_27, 89, 20, 33, by omega, by omega, refitP5_27_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb49 : b ≤ 49
    · refine ⟨refitP5_23, 89, 34, 49, by omega, by omega, refitP5_23_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb71 : b ≤ 71
    · refine ⟨refitP5_28, 89, 50, 71, by omega, by omega, refitP5_28_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb72 : b ≤ 72
    · refine ⟨refitP5_29, 89, 72, 72, by omega, by omega, refitP5_29_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb90 : b ≤ 90
    · refine ⟨refitP5_30, 89, 73, 90, by omega, by omega, refitP5_30_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb97 : b ≤ 97
    · refine ⟨refitP5_31, 89, 91, 97, by omega, by omega, refitP5_31_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_32, 89, 98, 100, by omega, by omega, refitP5_32_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refitP5_1, 89, 1, 17, by omega, by omega, refitP5_1_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb56 : b ≤ 56
    · refine ⟨refitP5_33, 89, 18, 56, by omega, by omega, refitP5_33_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_28, 89, 57, 100, by omega, by omega, refitP5_28_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb53 : b ≤ 53
    · refine ⟨refitP5_34, 89, 1, 53, by omega, by omega, refitP5_34_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_8, 89, 54, 100, by omega, by omega, refitP5_8_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP5_35, 89, 1, 100, by omega, by omega, refitP5_35_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_8_101 : schedule 2601 2900 8 101 130 44500000000000000 ⟨10540170173045214,39329917859938430,214183340642286⟩ 28282325810505468 8 refitP5_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP5_1_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP5_36, 94, 1, 2, by omega, by omega, refitP5_36_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb3 : b ≤ 3
    · refine ⟨refitP5_37, 94, 3, 3, by omega, by omega, refitP5_37_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP5_38, 90, 4, 8, by omega, by omega, refitP5_38_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb10 : b ≤ 10
    · refine ⟨refitP5_39, 89, 9, 10, by omega, by omega, refitP5_39_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb18 : b ≤ 18
    · refine ⟨refitP5_40, 89, 11, 18, by omega, by omega, refitP5_40_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb40 : b ≤ 40
    · refine ⟨refitP5_41, 89, 19, 40, by omega, by omega, refitP5_41_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb60 : b ≤ 60
    · refine ⟨refitP5_42, 89, 41, 60, by omega, by omega, refitP5_42_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb72 : b ≤ 72
    · refine ⟨refitP5_29, 89, 61, 72, by omega, by omega, refitP5_29_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb93 : b ≤ 93
    · refine ⟨refitP5_30, 89, 73, 93, by omega, by omega, refitP5_30_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb100 : b ≤ 100
    · refine ⟨refitP5_31, 89, 94, 100, by omega, by omega, refitP5_31_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb129 : b ≤ 129
    · refine ⟨refitP5_43, 89, 101, 129, by omega, by omega, refitP5_43_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_44, 89, 130, 130, by omega, by omega, refitP5_44_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb15 : b ≤ 15
    · refine ⟨refitP5_1, 89, 1, 15, by omega, by omega, refitP5_1_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb53 : b ≤ 53
    · refine ⟨refitP5_33, 89, 16, 53, by omega, by omega, refitP5_33_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_28, 89, 54, 130, by omega, by omega, refitP5_28_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb49 : b ≤ 49
    · refine ⟨refitP5_34, 89, 1, 49, by omega, by omega, refitP5_34_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_23, 89, 50, 130, by omega, by omega, refitP5_23_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP5_45, 89, 1, 130, by omega, by omega, refitP5_45_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_8_131 : schedule 2601 2900 8 131 190 44500000000000000 ⟨8366947599699182,22886995491529700,472740909277769⟩ 29904359142711948 5 refitP5_46 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP5_46_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP5_47, 92, 1, 2, by omega, by omega, refitP5_47_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb4 : b ≤ 4
    · refine ⟨refitP5_48, 92, 3, 4, by omega, by omega, refitP5_48_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb5 : b ≤ 5
    · refine ⟨refitP5_38, 90, 5, 5, by omega, by omega, refitP5_38_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb6 : b ≤ 6
    · refine ⟨refitP5_49, 89, 6, 6, by omega, by omega, refitP5_49_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP5_50, 89, 7, 8, by omega, by omega, refitP5_50_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP5_51, 89, 9, 9, by omega, by omega, refitP5_51_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb10 : b ≤ 10
    · refine ⟨refitP5_52, 89, 10, 10, by omega, by omega, refitP5_52_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb12 : b ≤ 12
    · refine ⟨refitP5_40, 89, 11, 12, by omega, by omega, refitP5_40_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb24 : b ≤ 24
    · refine ⟨refitP5_53, 89, 13, 24, by omega, by omega, refitP5_53_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb58 : b ≤ 58
    · refine ⟨refitP5_54, 89, 25, 58, by omega, by omega, refitP5_54_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb72 : b ≤ 72
    · refine ⟨refitP5_29, 89, 59, 72, by omega, by omega, refitP5_29_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb115 : b ≤ 115
    · refine ⟨refitP5_30, 89, 73, 115, by omega, by omega, refitP5_30_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_43, 89, 116, 190, by omega, by omega, refitP5_43_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb15 : b ≤ 15
    · refine ⟨refitP5_46, 89, 1, 15, by omega, by omega, refitP5_46_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb47 : b ≤ 47
    · refine ⟨refitP5_53, 89, 16, 47, by omega, by omega, refitP5_53_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb135 : b ≤ 135
    · refine ⟨refitP5_28, 89, 48, 135, by omega, by omega, refitP5_28_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_30, 89, 136, 190, by omega, by omega, refitP5_30_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb60 : b ≤ 60
    · refine ⟨refitP5_55, 89, 1, 60, by omega, by omega, refitP5_55_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_28, 89, 61, 190, by omega, by omega, refitP5_28_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb164 : b ≤ 164
    · refine ⟨refitP5_56, 89, 1, 164, by omega, by omega, refitP5_56_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_54, 89, 165, 190, by omega, by omega, refitP5_54_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_8_191 : schedule 2601 2900 8 191 300 44500000000000000 ⟨5822270484358673,33292928923160524,363556793773737⟩ 12303770282129094 8 refitP5_57 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP5_57_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP5_58, 93, 1, 2, by omega, by omega, refitP5_58_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb3 : b ≤ 3
    · refine ⟨refitP5_48, 92, 3, 3, by omega, by omega, refitP5_48_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb4 : b ≤ 4
    · refine ⟨refitP5_38, 90, 4, 4, by omega, by omega, refitP5_38_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP5_59, 89, 5, 8, by omega, by omega, refitP5_59_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb18 : b ≤ 18
    · refine ⟨refitP5_60, 89, 9, 18, by omega, by omega, refitP5_60_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb37 : b ≤ 37
    · refine ⟨refitP5_61, 89, 19, 37, by omega, by omega, refitP5_61_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb61 : b ≤ 61
    · refine ⟨refitP5_62, 89, 38, 61, by omega, by omega, refitP5_62_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb72 : b ≤ 72
    · refine ⟨refitP5_29, 89, 62, 72, by omega, by omega, refitP5_29_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb101 : b ≤ 101
    · refine ⟨refitP5_30, 89, 73, 101, by omega, by omega, refitP5_30_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb208 : b ≤ 208
    · refine ⟨refitP5_63, 89, 102, 208, by omega, by omega, refitP5_63_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_64, 89, 209, 300, by omega, by omega, refitP5_64_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb45 : b ≤ 45
    · refine ⟨refitP5_57, 89, 1, 45, by omega, by omega, refitP5_57_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb137 : b ≤ 137
    · refine ⟨refitP5_28, 89, 46, 137, by omega, by omega, refitP5_28_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_63, 89, 138, 300, by omega, by omega, refitP5_63_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb107 : b ≤ 107
    · refine ⟨refitP5_65, 89, 1, 107, by omega, by omega, refitP5_65_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_63, 89, 108, 300, by omega, by omega, refitP5_63_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb185 : b ≤ 185
    · refine ⟨refitP5_56, 89, 1, 185, by omega, by omega, refitP5_56_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_30, 89, 186, 300, by omega, by omega, refitP5_30_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_8_301 : schedule 2601 2900 8 301 398 44500000000000000 ⟨4262094750733150,24275209988539416,381534576004053⟩ 6142267443811370 11 refitP5_66 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP5_66_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP5_67, 90, 1, 2, by omega, by omega, refitP5_67_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb3 : b ≤ 3
    · refine ⟨refitP5_68, 90, 3, 3, by omega, by omega, refitP5_68_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb4 : b ≤ 4
    · refine ⟨refitP5_69, 89, 4, 4, by omega, by omega, refitP5_69_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refitP5_59, 89, 5, 7, by omega, by omega, refitP5_59_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb11 : b ≤ 11
    · refine ⟨refitP5_60, 89, 8, 11, by omega, by omega, refitP5_60_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb22 : b ≤ 22
    · refine ⟨refitP5_70, 89, 12, 22, by omega, by omega, refitP5_70_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb39 : b ≤ 39
    · refine ⟨refitP5_71, 89, 23, 39, by omega, by omega, refitP5_71_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb71 : b ≤ 71
    · refine ⟨refitP5_72, 89, 40, 71, by omega, by omega, refitP5_72_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb72 : b ≤ 72
    · refine ⟨refitP5_73, 89, 72, 72, by omega, by omega, refitP5_73_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb75 : b ≤ 75
    · refine ⟨refitP5_30, 89, 73, 75, by omega, by omega, refitP5_30_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb84 : b ≤ 84
    · refine ⟨refitP5_74, 89, 76, 84, by omega, by omega, refitP5_74_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb166 : b ≤ 166
    · refine ⟨refitP5_63, 89, 85, 166, by omega, by omega, refitP5_63_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb250 : b ≤ 250
    · refine ⟨refitP5_64, 89, 167, 250, by omega, by omega, refitP5_64_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_75, 89, 251, 398, by omega, by omega, refitP5_75_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb37 : b ≤ 37
    · refine ⟨refitP5_66, 89, 1, 37, by omega, by omega, refitP5_66_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb137 : b ≤ 137
    · refine ⟨refitP5_72, 89, 38, 137, by omega, by omega, refitP5_72_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb309 : b ≤ 309
    · refine ⟨refitP5_63, 89, 138, 309, by omega, by omega, refitP5_63_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_64, 89, 310, 398, by omega, by omega, refitP5_64_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb117 : b ≤ 117
    · refine ⟨refitP5_76, 89, 1, 117, by omega, by omega, refitP5_76_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_63, 89, 118, 398, by omega, by omega, refitP5_63_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb187 : b ≤ 187
    · refine ⟨refitP5_77, 89, 1, 187, by omega, by omega, refitP5_77_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_63, 89, 188, 398, by omega, by omega, refitP5_63_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_7_1 : schedule 2601 2900 7 1 60 39800000000000000 ⟨13210220760554430,35962242157554632,285587813323715⟩ 57791107809109912 9 refitP5_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP5_1_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb4 : b ≤ 4
    · refine ⟨refitP5_2, 93, 1, 4, by omega, by omega, refitP5_2_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP5_3, 92, 5, 8, by omega, by omega, refitP5_3_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP5_4, 91, 9, 9, by omega, by omega, refitP5_4_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb13 : b ≤ 13
    · refine ⟨refitP5_5, 89, 10, 13, by omega, by omega, refitP5_5_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb20 : b ≤ 20
    · refine ⟨refitP5_6, 89, 14, 20, by omega, by omega, refitP5_6_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb30 : b ≤ 30
    · refine ⟨refitP5_7, 89, 21, 30, by omega, by omega, refitP5_7_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb41 : b ≤ 41
    · refine ⟨refitP5_8, 89, 31, 41, by omega, by omega, refitP5_8_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb45 : b ≤ 45
    · refine ⟨refitP5_9, 89, 42, 45, by omega, by omega, refitP5_9_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb46 : b ≤ 46
    · refine ⟨refitP5_10, 89, 46, 46, by omega, by omega, refitP5_10_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb58 : b ≤ 58
    · refine ⟨refitP5_11, 89, 47, 58, by omega, by omega, refitP5_11_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_12, 89, 59, 60, by omega, by omega, refitP5_12_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refitP5_1, 89, 1, 17, by omega, by omega, refitP5_1_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb52 : b ≤ 52
    · refine ⟨refitP5_13, 89, 18, 52, by omega, by omega, refitP5_13_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_7, 89, 53, 60, by omega, by omega, refitP5_7_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb55 : b ≤ 55
    · refine ⟨refitP5_34, 89, 1, 55, by omega, by omega, refitP5_34_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_6, 89, 56, 60, by omega, by omega, refitP5_6_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP5_15, 89, 1, 60, by omega, by omega, refitP5_15_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_7_61 : schedule 2601 2900 7 61 70 39800000000000000 ⟨13210220760554430,34931262826159568,400141072367611⟩ 58363874104329392 9 refitP5_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP5_1_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb4 : b ≤ 4
    · refine ⟨refitP5_2, 93, 1, 4, by omega, by omega, refitP5_2_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP5_3, 92, 5, 8, by omega, by omega, refitP5_3_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP5_4, 91, 9, 9, by omega, by omega, refitP5_4_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb14 : b ≤ 14
    · refine ⟨refitP5_5, 89, 10, 14, by omega, by omega, refitP5_5_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb22 : b ≤ 22
    · refine ⟨refitP5_16, 89, 15, 22, by omega, by omega, refitP5_16_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb33 : b ≤ 33
    · refine ⟨refitP5_17, 89, 23, 33, by omega, by omega, refitP5_17_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb46 : b ≤ 46
    · refine ⟨refitP5_18, 89, 34, 46, by omega, by omega, refitP5_18_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb67 : b ≤ 67
    · refine ⟨refitP5_11, 89, 47, 67, by omega, by omega, refitP5_11_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_19, 89, 68, 70, by omega, by omega, refitP5_19_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refitP5_1, 89, 1, 17, by omega, by omega, refitP5_1_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb55 : b ≤ 55
    · refine ⟨refitP5_13, 89, 18, 55, by omega, by omega, refitP5_13_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_9, 89, 56, 70, by omega, by omega, refitP5_9_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb56 : b ≤ 56
    · refine ⟨refitP5_34, 89, 1, 56, by omega, by omega, refitP5_34_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_13, 89, 57, 70, by omega, by omega, refitP5_13_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP5_20, 89, 1, 70, by omega, by omega, refitP5_20_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_7_71 : schedule 2601 2900 7 71 85 39800000000000000 ⟨13210220760554430,34658427035689503,430456160197619⟩ 46111373911032512 9 refitP5_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP5_1_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb3 : b ≤ 3
    · refine ⟨refitP5_2, 93, 1, 3, by omega, by omega, refitP5_2_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refitP5_21, 91, 4, 7, by omega, by omega, refitP5_21_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP5_22, 90, 8, 9, by omega, by omega, refitP5_22_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb14 : b ≤ 14
    · refine ⟨refitP5_5, 89, 10, 14, by omega, by omega, refitP5_5_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb22 : b ≤ 22
    · refine ⟨refitP5_16, 89, 15, 22, by omega, by omega, refitP5_16_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb33 : b ≤ 33
    · refine ⟨refitP5_7, 89, 23, 33, by omega, by omega, refitP5_7_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb68 : b ≤ 68
    · refine ⟨refitP5_23, 89, 34, 68, by omega, by omega, refitP5_23_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb73 : b ≤ 73
    · refine ⟨refitP5_19, 89, 69, 73, by omega, by omega, refitP5_19_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_24, 89, 74, 85, by omega, by omega, refitP5_24_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refitP5_1, 89, 1, 17, by omega, by omega, refitP5_1_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb56 : b ≤ 56
    · refine ⟨refitP5_13, 89, 18, 56, by omega, by omega, refitP5_13_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_8, 89, 57, 85, by omega, by omega, refitP5_8_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb57 : b ≤ 57
    · refine ⟨refitP5_34, 89, 1, 57, by omega, by omega, refitP5_34_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_7, 89, 58, 85, by omega, by omega, refitP5_7_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP5_25, 89, 1, 85, by omega, by omega, refitP5_25_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_7_86 : schedule 2601 2900 7 86 100 39800000000000000 ⟨13210220760554430,37361210775012051,130146855828447⟩ 44309518084817480 9 refitP5_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP5_1_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb3 : b ≤ 3
    · refine ⟨refitP5_2, 93, 1, 3, by omega, by omega, refitP5_2_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP5_26, 90, 4, 9, by omega, by omega, refitP5_26_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb13 : b ≤ 13
    · refine ⟨refitP5_5, 89, 10, 13, by omega, by omega, refitP5_5_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb20 : b ≤ 20
    · refine ⟨refitP5_6, 89, 14, 20, by omega, by omega, refitP5_6_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb36 : b ≤ 36
    · refine ⟨refitP5_78, 89, 21, 36, by omega, by omega, refitP5_78_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb50 : b ≤ 50
    · refine ⟨refitP5_79, 89, 37, 50, by omega, by omega, refitP5_79_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb71 : b ≤ 71
    · refine ⟨refitP5_28, 89, 51, 71, by omega, by omega, refitP5_28_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb72 : b ≤ 72
    · refine ⟨refitP5_29, 89, 72, 72, by omega, by omega, refitP5_29_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb89 : b ≤ 89
    · refine ⟨refitP5_30, 89, 73, 89, by omega, by omega, refitP5_30_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb96 : b ≤ 96
    · refine ⟨refitP5_31, 89, 90, 96, by omega, by omega, refitP5_31_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_32, 89, 97, 100, by omega, by omega, refitP5_32_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refitP5_1, 89, 1, 17, by omega, by omega, refitP5_1_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb57 : b ≤ 57
    · refine ⟨refitP5_33, 89, 18, 57, by omega, by omega, refitP5_33_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_42, 89, 58, 100, by omega, by omega, refitP5_42_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb53 : b ≤ 53
    · refine ⟨refitP5_34, 89, 1, 53, by omega, by omega, refitP5_34_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_8, 89, 54, 100, by omega, by omega, refitP5_8_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP5_35, 89, 1, 100, by omega, by omega, refitP5_35_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_7_101 : schedule 2601 2900 7 101 130 39800000000000000 ⟨10428161065366878,36063019844839328,186817003402895⟩ 25263150714090444 8 refitP5_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP5_1_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP5_36, 93, 1, 2, by omega, by omega, refitP5_36_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb3 : b ≤ 3
    · refine ⟨refitP5_37, 93, 3, 3, by omega, by omega, refitP5_37_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP5_38, 90, 4, 8, by omega, by omega, refitP5_38_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb10 : b ≤ 10
    · refine ⟨refitP5_39, 89, 9, 10, by omega, by omega, refitP5_39_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb18 : b ≤ 18
    · refine ⟨refitP5_40, 89, 11, 18, by omega, by omega, refitP5_40_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb41 : b ≤ 41
    · refine ⟨refitP5_41, 89, 19, 41, by omega, by omega, refitP5_41_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb60 : b ≤ 60
    · refine ⟨refitP5_42, 89, 42, 60, by omega, by omega, refitP5_42_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb72 : b ≤ 72
    · refine ⟨refitP5_29, 89, 61, 72, by omega, by omega, refitP5_29_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb91 : b ≤ 91
    · refine ⟨refitP5_30, 89, 73, 91, by omega, by omega, refitP5_30_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb99 : b ≤ 99
    · refine ⟨refitP5_31, 89, 92, 99, by omega, by omega, refitP5_31_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb126 : b ≤ 126
    · refine ⟨refitP5_43, 89, 100, 126, by omega, by omega, refitP5_43_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_44, 89, 127, 130, by omega, by omega, refitP5_44_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb15 : b ≤ 15
    · refine ⟨refitP5_1, 89, 1, 15, by omega, by omega, refitP5_1_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb54 : b ≤ 54
    · refine ⟨refitP5_33, 89, 16, 54, by omega, by omega, refitP5_33_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_28, 89, 55, 130, by omega, by omega, refitP5_28_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb49 : b ≤ 49
    · refine ⟨refitP5_34, 89, 1, 49, by omega, by omega, refitP5_34_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_23, 89, 50, 130, by omega, by omega, refitP5_23_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP5_45, 89, 1, 130, by omega, by omega, refitP5_45_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_7_131 : schedule 2601 2900 7 131 190 39800000000000000 ⟨8366947599699181,20265274385753086,434858099580033⟩ 28087458284484724 5 refitP5_46 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP5_46_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP5_47, 92, 1, 2, by omega, by omega, refitP5_47_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb4 : b ≤ 4
    · refine ⟨refitP5_48, 91, 3, 4, by omega, by omega, refitP5_48_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb5 : b ≤ 5
    · refine ⟨refitP5_38, 90, 5, 5, by omega, by omega, refitP5_38_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb6 : b ≤ 6
    · refine ⟨refitP5_49, 89, 6, 6, by omega, by omega, refitP5_49_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP5_50, 89, 7, 8, by omega, by omega, refitP5_50_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP5_51, 89, 9, 9, by omega, by omega, refitP5_51_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb10 : b ≤ 10
    · refine ⟨refitP5_52, 89, 10, 10, by omega, by omega, refitP5_52_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb12 : b ≤ 12
    · refine ⟨refitP5_40, 89, 11, 12, by omega, by omega, refitP5_40_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb24 : b ≤ 24
    · refine ⟨refitP5_53, 89, 13, 24, by omega, by omega, refitP5_53_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb57 : b ≤ 57
    · refine ⟨refitP5_54, 89, 25, 57, by omega, by omega, refitP5_54_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb72 : b ≤ 72
    · refine ⟨refitP5_29, 89, 58, 72, by omega, by omega, refitP5_29_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb113 : b ≤ 113
    · refine ⟨refitP5_30, 89, 73, 113, by omega, by omega, refitP5_30_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_43, 89, 114, 190, by omega, by omega, refitP5_43_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb15 : b ≤ 15
    · refine ⟨refitP5_46, 89, 1, 15, by omega, by omega, refitP5_46_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb47 : b ≤ 47
    · refine ⟨refitP5_53, 89, 16, 47, by omega, by omega, refitP5_53_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb135 : b ≤ 135
    · refine ⟨refitP5_28, 89, 48, 135, by omega, by omega, refitP5_28_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_30, 89, 136, 190, by omega, by omega, refitP5_30_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb60 : b ≤ 60
    · refine ⟨refitP5_55, 89, 1, 60, by omega, by omega, refitP5_55_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_28, 89, 61, 190, by omega, by omega, refitP5_28_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb162 : b ≤ 162
    · refine ⟨refitP5_56, 89, 1, 162, by omega, by omega, refitP5_56_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_54, 89, 163, 190, by omega, by omega, refitP5_54_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_7_191 : schedule 2601 2900 7 191 300 39800000000000000 ⟨5759738510910047,30056063536853031,335086154270161⟩ 11265234745802366 8 refitP5_57 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP5_57_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP5_58, 92, 1, 2, by omega, by omega, refitP5_58_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb3 : b ≤ 3
    · refine ⟨refitP5_48, 91, 3, 3, by omega, by omega, refitP5_48_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb4 : b ≤ 4
    · refine ⟨refitP5_38, 90, 4, 4, by omega, by omega, refitP5_38_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP5_59, 89, 5, 8, by omega, by omega, refitP5_59_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb18 : b ≤ 18
    · refine ⟨refitP5_60, 89, 9, 18, by omega, by omega, refitP5_60_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb37 : b ≤ 37
    · refine ⟨refitP5_61, 89, 19, 37, by omega, by omega, refitP5_61_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb61 : b ≤ 61
    · refine ⟨refitP5_62, 89, 38, 61, by omega, by omega, refitP5_62_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb72 : b ≤ 72
    · refine ⟨refitP5_29, 89, 62, 72, by omega, by omega, refitP5_29_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb100 : b ≤ 100
    · refine ⟨refitP5_30, 89, 73, 100, by omega, by omega, refitP5_30_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb204 : b ≤ 204
    · refine ⟨refitP5_63, 89, 101, 204, by omega, by omega, refitP5_63_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_64, 89, 205, 300, by omega, by omega, refitP5_64_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb44 : b ≤ 44
    · refine ⟨refitP5_57, 89, 1, 44, by omega, by omega, refitP5_57_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb137 : b ≤ 137
    · refine ⟨refitP5_28, 89, 45, 137, by omega, by omega, refitP5_28_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_63, 89, 138, 300, by omega, by omega, refitP5_63_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb106 : b ≤ 106
    · refine ⟨refitP5_65, 89, 1, 106, by omega, by omega, refitP5_65_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_74, 89, 107, 300, by omega, by omega, refitP5_74_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb183 : b ≤ 183
    · refine ⟨refitP5_56, 89, 1, 183, by omega, by omega, refitP5_56_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_30, 89, 184, 300, by omega, by omega, refitP5_30_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_7_301 : schedule 2601 2900 7 301 398 39800000000000000 ⟨4262094750733150,22269245246356336,349954406393309⟩ 5637797319456736 11 refitP5_66 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP5_66_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP5_67, 90, 1, 2, by omega, by omega, refitP5_67_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb3 : b ≤ 3
    · refine ⟨refitP5_68, 90, 3, 3, by omega, by omega, refitP5_68_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb4 : b ≤ 4
    · refine ⟨refitP5_69, 89, 4, 4, by omega, by omega, refitP5_69_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refitP5_59, 89, 5, 7, by omega, by omega, refitP5_59_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb11 : b ≤ 11
    · refine ⟨refitP5_60, 89, 8, 11, by omega, by omega, refitP5_60_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb22 : b ≤ 22
    · refine ⟨refitP5_70, 89, 12, 22, by omega, by omega, refitP5_70_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb39 : b ≤ 39
    · refine ⟨refitP5_71, 89, 23, 39, by omega, by omega, refitP5_71_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb71 : b ≤ 71
    · refine ⟨refitP5_72, 89, 40, 71, by omega, by omega, refitP5_72_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb72 : b ≤ 72
    · refine ⟨refitP5_73, 89, 72, 72, by omega, by omega, refitP5_73_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb76 : b ≤ 76
    · refine ⟨refitP5_30, 89, 73, 76, by omega, by omega, refitP5_30_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb84 : b ≤ 84
    · refine ⟨refitP5_74, 89, 77, 84, by omega, by omega, refitP5_74_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb164 : b ≤ 164
    · refine ⟨refitP5_63, 89, 85, 164, by omega, by omega, refitP5_63_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb250 : b ≤ 250
    · refine ⟨refitP5_64, 89, 165, 250, by omega, by omega, refitP5_64_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_75, 89, 251, 398, by omega, by omega, refitP5_75_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb36 : b ≤ 36
    · refine ⟨refitP5_66, 89, 1, 36, by omega, by omega, refitP5_66_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb137 : b ≤ 137
    · refine ⟨refitP5_72, 89, 37, 137, by omega, by omega, refitP5_72_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb306 : b ≤ 306
    · refine ⟨refitP5_63, 89, 138, 306, by omega, by omega, refitP5_63_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_64, 89, 307, 398, by omega, by omega, refitP5_64_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb115 : b ≤ 115
    · refine ⟨refitP5_76, 89, 1, 115, by omega, by omega, refitP5_76_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_63, 89, 116, 398, by omega, by omega, refitP5_63_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb185 : b ≤ 185
    · refine ⟨refitP5_77, 89, 1, 185, by omega, by omega, refitP5_77_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_63, 89, 186, 398, by omega, by omega, refitP5_63_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_9_1 : schedule 2601 2900 9 1 60 49600000000000000 ⟨13352102101440388,43172847947966005,332705779751734⟩ 66908973950164008 9 refitP5_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP5_1_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb4 : b ≤ 4
    · refine ⟨refitP5_2, 94, 1, 4, by omega, by omega, refitP5_2_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP5_3, 93, 5, 8, by omega, by omega, refitP5_3_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP5_4, 93, 9, 9, by omega, by omega, refitP5_4_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb13 : b ≤ 13
    · refine ⟨refitP5_5, 89, 10, 13, by omega, by omega, refitP5_5_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb20 : b ≤ 20
    · refine ⟨refitP5_6, 89, 14, 20, by omega, by omega, refitP5_6_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb30 : b ≤ 30
    · refine ⟨refitP5_7, 89, 21, 30, by omega, by omega, refitP5_7_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb40 : b ≤ 40
    · refine ⟨refitP5_8, 89, 31, 40, by omega, by omega, refitP5_8_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb45 : b ≤ 45
    · refine ⟨refitP5_9, 89, 41, 45, by omega, by omega, refitP5_9_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb46 : b ≤ 46
    · refine ⟨refitP5_10, 89, 46, 46, by omega, by omega, refitP5_10_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb58 : b ≤ 58
    · refine ⟨refitP5_11, 89, 47, 58, by omega, by omega, refitP5_11_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_12, 89, 59, 60, by omega, by omega, refitP5_12_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refitP5_1, 89, 1, 17, by omega, by omega, refitP5_1_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb52 : b ≤ 52
    · refine ⟨refitP5_13, 89, 18, 52, by omega, by omega, refitP5_13_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_17, 89, 53, 60, by omega, by omega, refitP5_17_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb54 : b ≤ 54
    · refine ⟨refitP5_14, 89, 1, 54, by omega, by omega, refitP5_14_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_6, 89, 55, 60, by omega, by omega, refitP5_6_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP5_15, 89, 1, 60, by omega, by omega, refitP5_15_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_9_61 : schedule 2601 2900 9 61 70 49600000000000000 ⟨13352102101440388,41955108305203897,468010184503079⟩ 67585495973920728 9 refitP5_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP5_1_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb4 : b ≤ 4
    · refine ⟨refitP5_2, 94, 1, 4, by omega, by omega, refitP5_2_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP5_3, 93, 5, 8, by omega, by omega, refitP5_3_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP5_4, 93, 9, 9, by omega, by omega, refitP5_4_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb14 : b ≤ 14
    · refine ⟨refitP5_5, 89, 10, 14, by omega, by omega, refitP5_5_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb22 : b ≤ 22
    · refine ⟨refitP5_16, 89, 15, 22, by omega, by omega, refitP5_16_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb32 : b ≤ 32
    · refine ⟨refitP5_7, 89, 23, 32, by omega, by omega, refitP5_7_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb45 : b ≤ 45
    · refine ⟨refitP5_18, 89, 33, 45, by omega, by omega, refitP5_18_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb51 : b ≤ 51
    · refine ⟨refitP5_10, 89, 46, 51, by omega, by omega, refitP5_10_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb69 : b ≤ 69
    · refine ⟨refitP5_12, 89, 52, 69, by omega, by omega, refitP5_12_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_19, 89, 70, 70, by omega, by omega, refitP5_19_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refitP5_1, 89, 1, 17, by omega, by omega, refitP5_1_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb54 : b ≤ 54
    · refine ⟨refitP5_13, 89, 18, 54, by omega, by omega, refitP5_13_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_9, 89, 55, 70, by omega, by omega, refitP5_9_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb56 : b ≤ 56
    · refine ⟨refitP5_14, 89, 1, 56, by omega, by omega, refitP5_14_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_13, 89, 57, 70, by omega, by omega, refitP5_13_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP5_20, 89, 1, 70, by omega, by omega, refitP5_20_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_9_71 : schedule 2601 2900 9 71 85 49600000000000000 ⟨13352102101440388,41641657769527542,502838021800452⟩ 53351789564074032 9 refitP5_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP5_1_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb3 : b ≤ 3
    · refine ⟨refitP5_2, 94, 1, 3, by omega, by omega, refitP5_2_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refitP5_21, 93, 4, 7, by omega, by omega, refitP5_21_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP5_22, 91, 8, 9, by omega, by omega, refitP5_22_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb14 : b ≤ 14
    · refine ⟨refitP5_5, 89, 10, 14, by omega, by omega, refitP5_5_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb22 : b ≤ 22
    · refine ⟨refitP5_16, 89, 15, 22, by omega, by omega, refitP5_16_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb33 : b ≤ 33
    · refine ⟨refitP5_17, 89, 23, 33, by omega, by omega, refitP5_17_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb66 : b ≤ 66
    · refine ⟨refitP5_23, 89, 34, 66, by omega, by omega, refitP5_23_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb73 : b ≤ 73
    · refine ⟨refitP5_19, 89, 67, 73, by omega, by omega, refitP5_19_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_24, 89, 74, 85, by omega, by omega, refitP5_24_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refitP5_1, 89, 1, 17, by omega, by omega, refitP5_1_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb55 : b ≤ 55
    · refine ⟨refitP5_13, 89, 18, 55, by omega, by omega, refitP5_13_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_8, 89, 56, 85, by omega, by omega, refitP5_8_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb56 : b ≤ 56
    · refine ⟨refitP5_14, 89, 1, 56, by omega, by omega, refitP5_14_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_7, 89, 57, 85, by omega, by omega, refitP5_7_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP5_25, 89, 1, 85, by omega, by omega, refitP5_25_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_9_86 : schedule 2601 2900 9 86 100 49600000000000000 ⟨13352102101440388,44578447123435921,176528093588410⟩ 51393929994801784 9 refitP5_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP5_1_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb3 : b ≤ 3
    · refine ⟨refitP5_2, 94, 1, 3, by omega, by omega, refitP5_2_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP5_26, 91, 4, 9, by omega, by omega, refitP5_26_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb13 : b ≤ 13
    · refine ⟨refitP5_5, 89, 10, 13, by omega, by omega, refitP5_5_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb19 : b ≤ 19
    · refine ⟨refitP5_6, 89, 14, 19, by omega, by omega, refitP5_6_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb33 : b ≤ 33
    · refine ⟨refitP5_27, 89, 20, 33, by omega, by omega, refitP5_27_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb49 : b ≤ 49
    · refine ⟨refitP5_23, 89, 34, 49, by omega, by omega, refitP5_23_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb71 : b ≤ 71
    · refine ⟨refitP5_28, 89, 50, 71, by omega, by omega, refitP5_28_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb72 : b ≤ 72
    · refine ⟨refitP5_29, 89, 72, 72, by omega, by omega, refitP5_29_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb91 : b ≤ 91
    · refine ⟨refitP5_30, 89, 73, 91, by omega, by omega, refitP5_30_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb97 : b ≤ 97
    · refine ⟨refitP5_31, 89, 92, 97, by omega, by omega, refitP5_31_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_32, 89, 98, 100, by omega, by omega, refitP5_32_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb17 : b ≤ 17
    · refine ⟨refitP5_1, 89, 1, 17, by omega, by omega, refitP5_1_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb56 : b ≤ 56
    · refine ⟨refitP5_80, 89, 18, 56, by omega, by omega, refitP5_80_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_42, 89, 57, 100, by omega, by omega, refitP5_42_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb52 : b ≤ 52
    · refine ⟨refitP5_14, 89, 1, 52, by omega, by omega, refitP5_14_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_8, 89, 53, 100, by omega, by omega, refitP5_8_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP5_35, 89, 1, 100, by omega, by omega, refitP5_35_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_9_101 : schedule 2601 2900 9 101 130 49600000000000000 ⟨10652179280723550,42596815875037463,241549677881678⟩ 31422273614436776 8 refitP5_1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP5_1_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP5_36, 95, 1, 2, by omega, by omega, refitP5_36_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb3 : b ≤ 3
    · refine ⟨refitP5_37, 95, 3, 3, by omega, by omega, refitP5_37_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP5_38, 91, 4, 8, by omega, by omega, refitP5_38_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb10 : b ≤ 10
    · refine ⟨refitP5_39, 89, 9, 10, by omega, by omega, refitP5_39_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb18 : b ≤ 18
    · refine ⟨refitP5_40, 89, 11, 18, by omega, by omega, refitP5_40_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb40 : b ≤ 40
    · refine ⟨refitP5_41, 89, 19, 40, by omega, by omega, refitP5_41_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb60 : b ≤ 60
    · refine ⟨refitP5_42, 89, 41, 60, by omega, by omega, refitP5_42_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb72 : b ≤ 72
    · refine ⟨refitP5_29, 89, 61, 72, by omega, by omega, refitP5_29_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb93 : b ≤ 93
    · refine ⟨refitP5_30, 89, 73, 93, by omega, by omega, refitP5_30_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb101 : b ≤ 101
    · refine ⟨refitP5_31, 89, 94, 101, by omega, by omega, refitP5_31_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_43, 89, 102, 130, by omega, by omega, refitP5_43_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb15 : b ≤ 15
    · refine ⟨refitP5_1, 89, 1, 15, by omega, by omega, refitP5_1_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb52 : b ≤ 52
    · refine ⟨refitP5_33, 89, 16, 52, by omega, by omega, refitP5_33_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_28, 89, 53, 130, by omega, by omega, refitP5_28_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb49 : b ≤ 49
    · refine ⟨refitP5_34, 89, 1, 49, by omega, by omega, refitP5_34_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_23, 89, 50, 130, by omega, by omega, refitP5_23_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨refitP5_45, 89, 1, 130, by omega, by omega, refitP5_45_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_9_131 : schedule 2601 2900 9 131 190 49600000000000000 ⟨8457781746609788,25417882450395753,510623718975504⟩ 32445067399710132 5 refitP5_46 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP5_46_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP5_47, 93, 1, 2, by omega, by omega, refitP5_47_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb4 : b ≤ 4
    · refine ⟨refitP5_48, 93, 3, 4, by omega, by omega, refitP5_48_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb5 : b ≤ 5
    · refine ⟨refitP5_38, 91, 5, 5, by omega, by omega, refitP5_38_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb6 : b ≤ 6
    · refine ⟨refitP5_49, 89, 6, 6, by omega, by omega, refitP5_49_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP5_50, 89, 7, 8, by omega, by omega, refitP5_50_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb9 : b ≤ 9
    · refine ⟨refitP5_51, 89, 9, 9, by omega, by omega, refitP5_51_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb10 : b ≤ 10
    · refine ⟨refitP5_52, 89, 10, 10, by omega, by omega, refitP5_52_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb12 : b ≤ 12
    · refine ⟨refitP5_40, 89, 11, 12, by omega, by omega, refitP5_40_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb24 : b ≤ 24
    · refine ⟨refitP5_53, 89, 13, 24, by omega, by omega, refitP5_53_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb59 : b ≤ 59
    · refine ⟨refitP5_54, 89, 25, 59, by omega, by omega, refitP5_54_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb72 : b ≤ 72
    · refine ⟨refitP5_29, 89, 60, 72, by omega, by omega, refitP5_29_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb116 : b ≤ 116
    · refine ⟨refitP5_30, 89, 73, 116, by omega, by omega, refitP5_30_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_43, 89, 117, 190, by omega, by omega, refitP5_43_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb15 : b ≤ 15
    · refine ⟨refitP5_46, 89, 1, 15, by omega, by omega, refitP5_46_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb47 : b ≤ 47
    · refine ⟨refitP5_53, 89, 16, 47, by omega, by omega, refitP5_53_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb135 : b ≤ 135
    · refine ⟨refitP5_28, 89, 48, 135, by omega, by omega, refitP5_28_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_30, 89, 136, 190, by omega, by omega, refitP5_30_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb61 : b ≤ 61
    · refine ⟨refitP5_55, 89, 1, 61, by omega, by omega, refitP5_55_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_28, 89, 62, 190, by omega, by omega, refitP5_28_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb166 : b ≤ 166
    · refine ⟨refitP5_56, 89, 1, 166, by omega, by omega, refitP5_56_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_54, 89, 167, 190, by omega, by omega, refitP5_54_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_9_191 : schedule 2601 2900 9 191 300 49600000000000000 ⟨5822270484358672,36592326282916650,392027433277313⟩ 12823517126160954 8 refitP5_57 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP5_57_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP5_58, 93, 1, 2, by omega, by omega, refitP5_58_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb3 : b ≤ 3
    · refine ⟨refitP5_48, 93, 3, 3, by omega, by omega, refitP5_48_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb4 : b ≤ 4
    · refine ⟨refitP5_38, 91, 4, 4, by omega, by omega, refitP5_38_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb8 : b ≤ 8
    · refine ⟨refitP5_59, 89, 5, 8, by omega, by omega, refitP5_59_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb18 : b ≤ 18
    · refine ⟨refitP5_60, 89, 9, 18, by omega, by omega, refitP5_60_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb38 : b ≤ 38
    · refine ⟨refitP5_61, 89, 19, 38, by omega, by omega, refitP5_61_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb61 : b ≤ 61
    · refine ⟨refitP5_54, 89, 39, 61, by omega, by omega, refitP5_54_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb72 : b ≤ 72
    · refine ⟨refitP5_29, 89, 62, 72, by omega, by omega, refitP5_29_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb102 : b ≤ 102
    · refine ⟨refitP5_30, 89, 73, 102, by omega, by omega, refitP5_30_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb211 : b ≤ 211
    · refine ⟨refitP5_63, 89, 103, 211, by omega, by omega, refitP5_63_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_64, 89, 212, 300, by omega, by omega, refitP5_64_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb46 : b ≤ 46
    · refine ⟨refitP5_57, 89, 1, 46, by omega, by omega, refitP5_57_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb137 : b ≤ 137
    · refine ⟨refitP5_28, 89, 47, 137, by omega, by omega, refitP5_28_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_63, 89, 138, 300, by omega, by omega, refitP5_63_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb108 : b ≤ 108
    · refine ⟨refitP5_65, 89, 1, 108, by omega, by omega, refitP5_65_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_74, 89, 109, 300, by omega, by omega, refitP5_74_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb186 : b ≤ 186
    · refine ⟨refitP5_56, 89, 1, 186, by omega, by omega, refitP5_56_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_30, 89, 187, 300, by omega, by omega, refitP5_30_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_9_301 : schedule 2601 2900 9 301 398 49600000000000000 ⟨4309379388545227,26233890092910483,413114745614796⟩ 7068907239144997 11 refitP5_66 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, refitP5_66_checked2601_2900,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases eb2 : b ≤ 2
    · refine ⟨refitP5_67, 91, 1, 2, by omega, by omega, refitP5_67_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb3 : b ≤ 3
    · refine ⟨refitP5_68, 91, 3, 3, by omega, by omega, refitP5_68_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb4 : b ≤ 4
    · refine ⟨refitP5_69, 90, 4, 4, by omega, by omega, refitP5_69_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb7 : b ≤ 7
    · refine ⟨refitP5_59, 89, 5, 7, by omega, by omega, refitP5_59_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb11 : b ≤ 11
    · refine ⟨refitP5_60, 89, 8, 11, by omega, by omega, refitP5_60_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases eb22 : b ≤ 22
    · refine ⟨refitP5_70, 89, 12, 22, by omega, by omega, refitP5_70_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb39 : b ≤ 39
    · refine ⟨refitP5_71, 89, 23, 39, by omega, by omega, refitP5_71_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb71 : b ≤ 71
    · refine ⟨refitP5_72, 89, 40, 71, by omega, by omega, refitP5_72_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb72 : b ≤ 72
    · refine ⟨refitP5_73, 89, 72, 72, by omega, by omega, refitP5_73_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb75 : b ≤ 75
    · refine ⟨refitP5_30, 89, 73, 75, by omega, by omega, refitP5_30_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb83 : b ≤ 83
    · refine ⟨refitP5_74, 89, 76, 83, by omega, by omega, refitP5_74_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb168 : b ≤ 168
    · refine ⟨refitP5_63, 89, 84, 168, by omega, by omega, refitP5_63_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb250 : b ≤ 250
    · refine ⟨refitP5_64, 89, 169, 250, by omega, by omega, refitP5_64_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_75, 89, 251, 398, by omega, by omega, refitP5_75_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb37 : b ≤ 37
    · refine ⟨refitP5_66, 89, 1, 37, by omega, by omega, refitP5_66_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb137 : b ≤ 137
    · refine ⟨refitP5_72, 89, 38, 137, by omega, by omega, refitP5_72_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases eb312 : b ≤ 312
    · refine ⟨refitP5_63, 89, 138, 312, by omega, by omega, refitP5_63_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_64, 89, 313, 398, by omega, by omega, refitP5_64_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb118 : b ≤ 118
    · refine ⟨refitP5_76, 89, 1, 118, by omega, by omega, refitP5_76_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_63, 89, 119, 398, by omega, by omega, refitP5_63_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases eb188 : b ≤ 188
    · refine ⟨refitP5_77, 89, 1, 188, by omega, by omega, refitP5_77_checked2601_2900, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨refitP5_63, 89, 189, 398, by omega, by omega, refitP5_63_checked2601_2900, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem projected2601_8_tight {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179050 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : 2601 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2900)
    (hp : Triad p 8 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 44500000000000000 := by
  by_cases b60 : a ≤ 60
  · exact schedule_count hlo hhi hl hh proof2601_8_1 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b70 : a ≤ 70
  · exact schedule_count hlo hhi hl hh proof2601_8_61 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b85 : a ≤ 85
  · exact schedule_count hlo hhi hl hh proof2601_8_71 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b100 : a ≤ 100
  · exact schedule_count hlo hhi hl hh proof2601_8_86 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b130 : a ≤ 130
  · exact schedule_count hlo hhi hl hh proof2601_8_101 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b190 : a ≤ 190
  · exact schedule_count hlo hhi hl hh proof2601_8_131 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b300 : a ≤ 300
  · exact schedule_count hlo hhi hl hh proof2601_8_191 hp ha hp0 (by omega) (by omega) hs hz
  · exact schedule_count hlo hhi hl hh proof2601_8_301 hp ha hp0 (by omega) (by omega) hs hz

theorem projected2601_8 {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179050 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : 2601 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2900)
    (hp : Triad p 8 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 55500000000000000 := by
  exact (projected2601_8_tight hlo hhi hl hh hp ha hp0 ham hs hz).trans (by decide)

#print axioms projected2601_8_tight

theorem projected2601_7_tight {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179050 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : 2601 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2900)
    (hp : Triad p 7 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 39800000000000000 := by
  by_cases b60 : a ≤ 60
  · exact schedule_count hlo hhi hl hh proof2601_7_1 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b70 : a ≤ 70
  · exact schedule_count hlo hhi hl hh proof2601_7_61 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b85 : a ≤ 85
  · exact schedule_count hlo hhi hl hh proof2601_7_71 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b100 : a ≤ 100
  · exact schedule_count hlo hhi hl hh proof2601_7_86 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b130 : a ≤ 130
  · exact schedule_count hlo hhi hl hh proof2601_7_101 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b190 : a ≤ 190
  · exact schedule_count hlo hhi hl hh proof2601_7_131 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b300 : a ≤ 300
  · exact schedule_count hlo hhi hl hh proof2601_7_191 hp ha hp0 (by omega) (by omega) hs hz
  · exact schedule_count hlo hhi hl hh proof2601_7_301 hp ha hp0 (by omega) (by omega) hs hz
#print axioms projected2601_7_tight

theorem projected2601_9_tight {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179050 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : 2601 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2900)
    (hp : Triad p 9 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 49600000000000000 := by
  by_cases b60 : a ≤ 60
  · exact schedule_count hlo hhi hl hh proof2601_9_1 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b70 : a ≤ 70
  · exact schedule_count hlo hhi hl hh proof2601_9_61 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b85 : a ≤ 85
  · exact schedule_count hlo hhi hl hh proof2601_9_71 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b100 : a ≤ 100
  · exact schedule_count hlo hhi hl hh proof2601_9_86 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b130 : a ≤ 130
  · exact schedule_count hlo hhi hl hh proof2601_9_101 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b190 : a ≤ 190
  · exact schedule_count hlo hhi hl hh proof2601_9_131 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b300 : a ≤ 300
  · exact schedule_count hlo hhi hl hh proof2601_9_191 hp ha hp0 (by omega) (by omega) hs hz
  · exact schedule_count hlo hhi hl hh proof2601_9_301 hp ha hp0 (by omega) (by omega) hs hz
#print axioms projected2601_9_tight

end Koala7039.Projection.Cases

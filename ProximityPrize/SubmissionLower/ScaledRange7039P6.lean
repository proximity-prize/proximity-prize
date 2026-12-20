import ProximityPrize.SubmissionLower.ScaledFund7039
import ProximityPrize.SubmissionLower.ScaledRows7039C1
import ProximityPrize.SubmissionLower.ScaledRows7039C3
import ProximityPrize.SubmissionLower.ScaledRows7039C4
import ProximityPrize.SubmissionLower.ScaledRows7039C5
import ProximityPrize.SubmissionLower.ScaledRows7039C6
import ProximityPrize.SubmissionLower.ScaledRows7039C7
import ProximityPrize.SubmissionLower.ScaledRows7039C8
import ProximityPrize.SubmissionLower.ScaledRows7039C10
import ProximityPrize.SubmissionLower.ScaledRows7039C12
import ProximityPrize.SubmissionLower.ScaledRows7039C13
import ProximityPrize.SubmissionLower.ScaledRows7039C14
import ProximityPrize.SubmissionLower.ScaledRows7039C15
import ProximityPrize.SubmissionLower.ScaledRows7039C16
import ProximityPrize.SubmissionLower.ScaledRows7039C17
import ProximityPrize.SubmissionLower.ScaledRows7039C18
import ProximityPrize.SubmissionLower.ScaledRows7039C20
import ProximityPrize.SubmissionLower.ScaledRows7039C22
import ProximityPrize.SubmissionLower.ScaledRows7039C23
import ProximityPrize.SubmissionLower.ScaledRows7039C24
import ProximityPrize.SubmissionLower.ScaledRows7039C26
import ProximityPrize.SubmissionLower.ScaledRows7039C27
import ProximityPrize.SubmissionLower.ScaledRows7039C28

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

theorem proof3201_8_1 : schedule 3201 3429 8 1 37 23750000000000000 ⟨3402640000000000, 46502157499998765, 12210000000000⟩ 0 1 sheet12 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry12_3201,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e1 : b ≤ 1
    · refine ⟨sheet31, 89, 1, 1, by omega, by omega, entry31_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet31, 89, 2, 9, by omega, by omega, entry31_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet29, 89, 10, 11, by omega, by omega, entry29_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e13 : b ≤ 13
    · refine ⟨sheet32, 89, 12, 13, by omega, by omega, entry32_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e16 : b ≤ 16
    · refine ⟨sheet44, 89, 14, 16, by omega, by omega, entry44_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e20 : b ≤ 20
    · refine ⟨sheet71, 89, 17, 20, by omega, by omega, entry71_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e27 : b ≤ 27
    · refine ⟨sheet90, 89, 21, 27, by omega, by omega, entry90_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e36 : b ≤ 36
    · refine ⟨sheet122, 89, 28, 36, by omega, by omega, entry122_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet132, 89, 37, 37, by omega, by omega, entry132_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e18 : b ≤ 18
    · refine ⟨sheet31, 89, 1, 18, by omega, by omega, entry31_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet71, 89, 19, 37, by omega, by omega, entry71_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e27 : b ≤ 27
    · refine ⟨sheet31, 89, 1, 27, by omega, by omega, entry31_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet122, 89, 28, 37, by omega, by omega, entry122_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨sheet44, 89, 1, 37, by omega, by omega, entry44_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_8_38 : schedule 3201 3429 8 38 60 23750000000000000 ⟨3402640000000000, 46208599999998765, 27100000000000⟩ 0 1 sheet12 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry12_3201,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e1 : b ≤ 1
    · refine ⟨sheet31, 89, 1, 1, by omega, by omega, entry31_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet31, 89, 2, 9, by omega, by omega, entry31_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet29, 89, 10, 11, by omega, by omega, entry29_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e13 : b ≤ 13
    · refine ⟨sheet32, 89, 12, 13, by omega, by omega, entry32_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e16 : b ≤ 16
    · refine ⟨sheet44, 89, 14, 16, by omega, by omega, entry44_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e20 : b ≤ 20
    · refine ⟨sheet71, 89, 17, 20, by omega, by omega, entry71_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e27 : b ≤ 27
    · refine ⟨sheet90, 89, 21, 27, by omega, by omega, entry90_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e36 : b ≤ 36
    · refine ⟨sheet122, 89, 28, 36, by omega, by omega, entry122_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e45 : b ≤ 45
    · refine ⟨sheet132, 89, 37, 45, by omega, by omega, entry132_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e51 : b ≤ 51
    · refine ⟨sheet145, 89, 46, 51, by omega, by omega, entry145_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e56 : b ≤ 56
    · refine ⟨sheet156, 89, 52, 56, by omega, by omega, entry156_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet146, 89, 57, 60, by omega, by omega, entry146_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e18 : b ≤ 18
    · refine ⟨sheet31, 89, 1, 18, by omega, by omega, entry31_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e40 : b ≤ 40
    · refine ⟨sheet71, 89, 19, 40, by omega, by omega, entry71_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet132, 89, 41, 60, by omega, by omega, entry132_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e27 : b ≤ 27
    · refine ⟨sheet31, 89, 1, 27, by omega, by omega, entry31_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet122, 89, 28, 60, by omega, by omega, entry122_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨sheet44, 89, 1, 60, by omega, by omega, entry44_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_8_61 : schedule 3201 3429 8 61 89 23750000000000000 ⟨3156520000000000, 38081307499998765, 250830000000000⟩ 15503100000000000 7 sheet74 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry74_3201,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e7 : b ≤ 7
    · refine ⟨sheet31, 89, 1, 7, by omega, by omega, entry31_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e14 : b ≤ 14
    · refine ⟨sheet78, 89, 8, 14, by omega, by omega, entry78_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e31 : b ≤ 31
    · refine ⟨sheet139, 89, 15, 31, by omega, by omega, entry139_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e36 : b ≤ 36
    · refine ⟨sheet122, 89, 32, 36, by omega, by omega, entry122_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e47 : b ≤ 47
    · refine ⟨sheet132, 89, 37, 47, by omega, by omega, entry132_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet202, 89, 48, 89, by omega, by omega, entry202_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e30 : b ≤ 30
    · refine ⟨sheet74, 89, 1, 30, by omega, by omega, entry74_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e62 : b ≤ 62
    · refine ⟨sheet139, 89, 31, 62, by omega, by omega, entry139_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet202, 89, 63, 89, by omega, by omega, entry202_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e44 : b ≤ 44
    · refine ⟨sheet74, 89, 1, 44, by omega, by omega, entry74_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet139, 89, 45, 89, by omega, by omega, entry139_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e57 : b ≤ 57
    · refine ⟨sheet78, 89, 1, 57, by omega, by omega, entry78_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet202, 89, 58, 89, by omega, by omega, entry202_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_8_90 : schedule 3201 3429 8 90 140 23750000000000000 ⟨3106450000000000, 35140012499998765, 250760000000000⟩ 15236800000000000 7 sheet99 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry99_3201,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e7 : b ≤ 7
    · refine ⟨sheet31, 89, 1, 7, by omega, by omega, entry31_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e13 : b ≤ 13
    · refine ⟨sheet78, 89, 8, 13, by omega, by omega, entry78_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e29 : b ≤ 29
    · refine ⟨sheet139, 89, 14, 29, by omega, by omega, entry139_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e79 : b ≤ 79
    · refine ⟨sheet182, 89, 30, 79, by omega, by omega, entry182_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet223, 89, 80, 140, by omega, by omega, entry223_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e39 : b ≤ 39
    · refine ⟨sheet99, 89, 1, 39, by omega, by omega, entry99_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet182, 89, 40, 140, by omega, by omega, entry182_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e58 : b ≤ 58
    · refine ⟨sheet99, 89, 1, 58, by omega, by omega, entry99_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet182, 89, 59, 140, by omega, by omega, entry182_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e77 : b ≤ 77
    · refine ⟨sheet99, 89, 1, 77, by omega, by omega, entry99_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet223, 89, 78, 140, by omega, by omega, entry223_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_8_141 : schedule 3201 3429 8 141 235 23750000000000000 ⟨3043860000000000, 28306699999998765, 266540000000000⟩ 15978400000000000 6 sheet97 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry97_3201,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e6 : b ≤ 6
    · refine ⟨sheet31, 89, 1, 6, by omega, by omega, entry31_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e16 : b ≤ 16
    · refine ⟨sheet107, 89, 7, 16, by omega, by omega, entry107_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e24 : b ≤ 24
    · refine ⟨sheet139, 89, 17, 24, by omega, by omega, entry139_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e70 : b ≤ 70
    · refine ⟨sheet192, 89, 25, 70, by omega, by omega, entry192_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e142 : b ≤ 142
    · refine ⟨sheet223, 89, 71, 142, by omega, by omega, entry223_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet231, 89, 143, 235, by omega, by omega, entry231_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e35 : b ≤ 35
    · refine ⟨sheet97, 89, 1, 35, by omega, by omega, entry97_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e137 : b ≤ 137
    · refine ⟨sheet192, 89, 36, 137, by omega, by omega, entry192_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet231, 89, 138, 235, by omega, by omega, entry231_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e51 : b ≤ 51
    · refine ⟨sheet97, 89, 1, 51, by omega, by omega, entry97_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e200 : b ≤ 200
    · refine ⟨sheet192, 89, 52, 200, by omega, by omega, entry192_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet231, 89, 201, 235, by omega, by omega, entry231_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e63 : b ≤ 63
    · refine ⟨sheet107, 89, 1, 63, by omega, by omega, entry107_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet192, 89, 64, 235, by omega, by omega, entry192_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_8_236 : schedule 3201 3429 8 236 355 23750000000000000 ⟨2397740000000000, 21578699999998765, 259000000000000⟩ 23274100000000000 6 sheet117 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry117_3201,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e5 : b ≤ 5
    · refine ⟨sheet31, 89, 1, 5, by omega, by omega, entry31_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet79, 89, 6, 6, by omega, by omega, entry79_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e12 : b ≤ 12
    · refine ⟨sheet107, 89, 7, 12, by omega, by omega, entry107_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e34 : b ≤ 34
    · refine ⟨sheet172, 89, 13, 34, by omega, by omega, entry172_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e52 : b ≤ 52
    · refine ⟨sheet192, 89, 35, 52, by omega, by omega, entry192_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e141 : b ≤ 141
    · refine ⟨sheet219, 89, 53, 141, by omega, by omega, entry219_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet225, 89, 142, 355, by omega, by omega, entry225_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e30 : b ≤ 30
    · refine ⟨sheet117, 89, 1, 30, by omega, by omega, entry117_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e102 : b ≤ 102
    · refine ⟨sheet192, 89, 31, 102, by omega, by omega, entry192_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e198 : b ≤ 198
    · refine ⟨sheet223, 89, 103, 198, by omega, by omega, entry223_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet231, 89, 199, 355, by omega, by omega, entry231_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e44 : b ≤ 44
    · refine ⟨sheet117, 89, 1, 44, by omega, by omega, entry117_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e149 : b ≤ 149
    · refine ⟨sheet192, 89, 45, 149, by omega, by omega, entry192_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet231, 89, 150, 355, by omega, by omega, entry231_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e59 : b ≤ 59
    · refine ⟨sheet117, 89, 1, 59, by omega, by omega, entry117_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet219, 89, 60, 355, by omega, by omega, entry219_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_8_356 : schedule 3201 3429 8 356 490 23750000000000000 ⟨3012460000000000, 14523499999998765, 245230000000000⟩ 14056400000000000 4 sheet91 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry91_3201,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e4 : b ≤ 4
    · refine ⟨sheet26, 89, 1, 4, by omega, by omega, entry26_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet79, 89, 5, 6, by omega, by omega, entry79_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e12 : b ≤ 12
    · refine ⟨sheet129, 89, 7, 12, by omega, by omega, entry129_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e24 : b ≤ 24
    · refine ⟨sheet172, 89, 13, 24, by omega, by omega, entry172_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e36 : b ≤ 36
    · refine ⟨sheet192, 89, 25, 36, by omega, by omega, entry192_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e69 : b ≤ 69
    · refine ⟨sheet224, 89, 37, 69, by omega, by omega, entry224_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e92 : b ≤ 92
    · refine ⟨sheet219, 89, 70, 92, by omega, by omega, entry219_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e174 : b ≤ 174
    · refine ⟨sheet232, 89, 93, 174, by omega, by omega, entry232_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e275 : b ≤ 275
    · refine ⟨sheet225, 89, 175, 275, by omega, by omega, entry225_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet229, 89, 276, 490, by omega, by omega, entry229_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e20 : b ≤ 20
    · refine ⟨sheet117, 89, 1, 20, by omega, by omega, entry117_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e47 : b ≤ 47
    · refine ⟨sheet172, 89, 21, 47, by omega, by omega, entry172_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e133 : b ≤ 133
    · refine ⟨sheet224, 89, 48, 133, by omega, by omega, entry224_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e316 : b ≤ 316
    · refine ⟨sheet232, 89, 134, 316, by omega, by omega, entry232_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet229, 89, 317, 490, by omega, by omega, entry229_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e30 : b ≤ 30
    · refine ⟨sheet117, 89, 1, 30, by omega, by omega, entry117_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e104 : b ≤ 104
    · refine ⟨sheet192, 89, 31, 104, by omega, by omega, entry192_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e434 : b ≤ 434
    · refine ⟨sheet232, 89, 105, 434, by omega, by omega, entry232_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet229, 89, 435, 490, by omega, by omega, entry229_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e48 : b ≤ 48
    · refine ⟨sheet129, 89, 1, 48, by omega, by omega, entry129_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e244 : b ≤ 244
    · refine ⟨sheet224, 89, 49, 244, by omega, by omega, entry224_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet232, 89, 245, 490, by omega, by omega, entry232_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem projected3201_8 {u del} {M : P1.ModelAt 35193 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179011 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 151 ≤ M.overhead) (hhi : M.overhead ≤ 3429)
    (hl : 3201 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3429)
    (hp : Triad p 8 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 490)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 23750000000000000 := by
  by_cases b37 : a ≤ 37
  · exact schedule_count hlo hhi hl hh proof3201_8_1 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b60 : a ≤ 60
  · exact schedule_count hlo hhi hl hh proof3201_8_38 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b89 : a ≤ 89
  · exact schedule_count hlo hhi hl hh proof3201_8_61 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b140 : a ≤ 140
  · exact schedule_count hlo hhi hl hh proof3201_8_90 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b235 : a ≤ 235
  · exact schedule_count hlo hhi hl hh proof3201_8_141 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b355 : a ≤ 355
  · exact schedule_count hlo hhi hl hh proof3201_8_236 hp ha hp0 (by omega) (by omega) hs hz
  · exact schedule_count hlo hhi hl hh proof3201_8_356 hp ha hp0 (by omega) (by omega) hs hz

end Koala7039.Projection.Cases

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

theorem proof3201_9_1 : schedule 3201 3429 9 1 37 26700000000000000 ⟨3402640000000000, 52175837499998765, 12210000000000⟩ 0 1 sheet12 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry12_3201,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e1 : b ≤ 1
    · refine ⟨sheet31, 89, 1, 1, by omega, by omega, entry31_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e10 : b ≤ 10
    · refine ⟨sheet31, 89, 2, 10, by omega, by omega, entry31_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e13 : b ≤ 13
    · refine ⟨sheet32, 89, 11, 13, by omega, by omega, entry32_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e17 : b ≤ 17
    · refine ⟨sheet44, 89, 14, 17, by omega, by omega, entry44_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e21 : b ≤ 21
    · refine ⟨sheet71, 89, 18, 21, by omega, by omega, entry71_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e29 : b ≤ 29
    · refine ⟨sheet90, 89, 22, 29, by omega, by omega, entry90_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet122, 89, 30, 37, by omega, by omega, entry122_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e19 : b ≤ 19
    · refine ⟨sheet31, 89, 1, 19, by omega, by omega, entry31_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet90, 89, 20, 37, by omega, by omega, entry90_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e29 : b ≤ 29
    · refine ⟨sheet31, 89, 1, 29, by omega, by omega, entry31_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet122, 89, 30, 37, by omega, by omega, entry122_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨sheet44, 89, 1, 37, by omega, by omega, entry44_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_9_38 : schedule 3201 3429 9 38 60 26700000000000000 ⟨3402640000000000, 51959679999998765, 21940000000000⟩ 0 1 sheet12 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry12_3201,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e1 : b ≤ 1
    · refine ⟨sheet31, 89, 1, 1, by omega, by omega, entry31_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e10 : b ≤ 10
    · refine ⟨sheet31, 89, 2, 10, by omega, by omega, entry31_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e13 : b ≤ 13
    · refine ⟨sheet32, 89, 11, 13, by omega, by omega, entry32_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e17 : b ≤ 17
    · refine ⟨sheet44, 89, 14, 17, by omega, by omega, entry44_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e21 : b ≤ 21
    · refine ⟨sheet71, 89, 18, 21, by omega, by omega, entry71_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e29 : b ≤ 29
    · refine ⟨sheet90, 89, 22, 29, by omega, by omega, entry90_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e38 : b ≤ 38
    · refine ⟨sheet122, 89, 30, 38, by omega, by omega, entry122_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e47 : b ≤ 47
    · refine ⟨sheet132, 89, 39, 47, by omega, by omega, entry132_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e53 : b ≤ 53
    · refine ⟨sheet145, 89, 48, 53, by omega, by omega, entry145_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e58 : b ≤ 58
    · refine ⟨sheet156, 89, 54, 58, by omega, by omega, entry156_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet146, 89, 59, 60, by omega, by omega, entry146_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e19 : b ≤ 19
    · refine ⟨sheet31, 89, 1, 19, by omega, by omega, entry31_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e57 : b ≤ 57
    · refine ⟨sheet90, 89, 20, 57, by omega, by omega, entry90_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet146, 89, 58, 60, by omega, by omega, entry146_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e29 : b ≤ 29
    · refine ⟨sheet31, 89, 1, 29, by omega, by omega, entry31_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet122, 89, 30, 60, by omega, by omega, entry122_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨sheet44, 89, 1, 60, by omega, by omega, entry44_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_9_61 : schedule 3201 3429 9 61 89 26700000000000000 ⟨3156520000000000, 43086424999998765, 273940000000000⟩ 16612800000000000 7 sheet74 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry74_3201,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e7 : b ≤ 7
    · refine ⟨sheet31, 89, 1, 7, by omega, by omega, entry31_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e15 : b ≤ 15
    · refine ⟨sheet78, 89, 8, 15, by omega, by omega, entry78_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e33 : b ≤ 33
    · refine ⟨sheet139, 89, 16, 33, by omega, by omega, entry139_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e38 : b ≤ 38
    · refine ⟨sheet122, 89, 34, 38, by omega, by omega, entry122_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e50 : b ≤ 50
    · refine ⟨sheet132, 89, 39, 50, by omega, by omega, entry132_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet202, 89, 51, 89, by omega, by omega, entry202_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e32 : b ≤ 32
    · refine ⟨sheet74, 89, 1, 32, by omega, by omega, entry74_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e65 : b ≤ 65
    · refine ⟨sheet139, 89, 33, 65, by omega, by omega, entry139_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet202, 89, 66, 89, by omega, by omega, entry202_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e48 : b ≤ 48
    · refine ⟨sheet74, 89, 1, 48, by omega, by omega, entry74_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet202, 89, 49, 89, by omega, by omega, entry202_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e60 : b ≤ 60
    · refine ⟨sheet78, 89, 1, 60, by omega, by omega, entry78_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet202, 89, 61, 89, by omega, by omega, entry202_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_9_90 : schedule 3201 3429 9 90 140 26700000000000000 ⟨3106050000000000, 40000862499998765, 270970000000000⟩ 16257900000000000 7 sheet99 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry99_3201,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e7 : b ≤ 7
    · refine ⟨sheet31, 89, 1, 7, by omega, by omega, entry31_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e14 : b ≤ 14
    · refine ⟨sheet78, 89, 8, 14, by omega, by omega, entry78_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e30 : b ≤ 30
    · refine ⟨sheet139, 89, 15, 30, by omega, by omega, entry139_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e83 : b ≤ 83
    · refine ⟨sheet182, 89, 31, 83, by omega, by omega, entry182_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet223, 89, 84, 140, by omega, by omega, entry223_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e42 : b ≤ 42
    · refine ⟨sheet99, 89, 1, 42, by omega, by omega, entry99_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet182, 89, 43, 140, by omega, by omega, entry182_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e62 : b ≤ 62
    · refine ⟨sheet99, 89, 1, 62, by omega, by omega, entry99_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet182, 89, 63, 140, by omega, by omega, entry182_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e82 : b ≤ 82
    · refine ⟨sheet99, 89, 1, 82, by omega, by omega, entry99_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet223, 89, 83, 140, by omega, by omega, entry223_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_9_141 : schedule 3201 3429 9 141 235 26700000000000000 ⟨3043860000000000, 32950907499998765, 283010000000000⟩ 16943400000000000 6 sheet97 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry97_3201,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e6 : b ≤ 6
    · refine ⟨sheet31, 89, 1, 6, by omega, by omega, entry31_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e17 : b ≤ 17
    · refine ⟨sheet107, 89, 7, 17, by omega, by omega, entry107_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e25 : b ≤ 25
    · refine ⟨sheet139, 89, 18, 25, by omega, by omega, entry139_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e74 : b ≤ 74
    · refine ⟨sheet192, 89, 26, 74, by omega, by omega, entry192_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e148 : b ≤ 148
    · refine ⟨sheet223, 89, 75, 148, by omega, by omega, entry223_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet231, 89, 149, 235, by omega, by omega, entry231_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e38 : b ≤ 38
    · refine ⟨sheet97, 89, 1, 38, by omega, by omega, entry97_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e144 : b ≤ 144
    · refine ⟨sheet192, 89, 39, 144, by omega, by omega, entry192_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet231, 89, 145, 235, by omega, by omega, entry231_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e56 : b ≤ 56
    · refine ⟨sheet97, 89, 1, 56, by omega, by omega, entry97_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e211 : b ≤ 211
    · refine ⟨sheet192, 89, 57, 211, by omega, by omega, entry192_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet231, 89, 212, 235, by omega, by omega, entry231_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e67 : b ≤ 67
    · refine ⟨sheet107, 89, 1, 67, by omega, by omega, entry107_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet223, 89, 68, 235, by omega, by omega, entry223_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_9_236 : schedule 3201 3429 9 236 355 26700000000000000 ⟨2396510000000000, 25178344999998765, 279290000000000⟩ 26398000000000000 6 sheet128 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry128_3201,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e6 : b ≤ 6
    · refine ⟨sheet26, 89, 1, 6, by omega, by omega, entry26_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e13 : b ≤ 13
    · refine ⟨sheet107, 89, 7, 13, by omega, by omega, entry107_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e37 : b ≤ 37
    · refine ⟨sheet172, 89, 14, 37, by omega, by omega, entry172_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e56 : b ≤ 56
    · refine ⟨sheet192, 89, 38, 56, by omega, by omega, entry192_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e153 : b ≤ 153
    · refine ⟨sheet219, 89, 57, 153, by omega, by omega, entry219_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet225, 89, 154, 355, by omega, by omega, entry225_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e38 : b ≤ 38
    · refine ⟨sheet128, 89, 1, 38, by omega, by omega, entry128_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e109 : b ≤ 109
    · refine ⟨sheet192, 89, 39, 109, by omega, by omega, entry192_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet231, 89, 110, 355, by omega, by omega, entry231_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e57 : b ≤ 57
    · refine ⟨sheet128, 89, 1, 57, by omega, by omega, entry128_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet219, 89, 58, 355, by omega, by omega, entry219_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e74 : b ≤ 74
    · refine ⟨sheet128, 89, 1, 74, by omega, by omega, entry128_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet223, 89, 75, 355, by omega, by omega, entry223_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_9_356 : schedule 3201 3429 9 356 490 26700000000000000 ⟨3011450000000000, 17372812499998765, 265980000000000⟩ 15983900000000000 4 sheet91 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry91_3201,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e4 : b ≤ 4
    · refine ⟨sheet26, 89, 1, 4, by omega, by omega, entry26_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e7 : b ≤ 7
    · refine ⟨sheet79, 89, 5, 7, by omega, by omega, entry79_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e13 : b ≤ 13
    · refine ⟨sheet129, 89, 8, 13, by omega, by omega, entry129_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e26 : b ≤ 26
    · refine ⟨sheet172, 89, 14, 26, by omega, by omega, entry172_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e39 : b ≤ 39
    · refine ⟨sheet192, 89, 27, 39, by omega, by omega, entry192_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e75 : b ≤ 75
    · refine ⟨sheet224, 89, 40, 75, by omega, by omega, entry224_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e102 : b ≤ 102
    · refine ⟨sheet219, 89, 76, 102, by omega, by omega, entry219_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e191 : b ≤ 191
    · refine ⟨sheet232, 89, 103, 191, by omega, by omega, entry232_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e328 : b ≤ 328
    · refine ⟨sheet225, 89, 192, 328, by omega, by omega, entry225_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet229, 89, 329, 490, by omega, by omega, entry229_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e26 : b ≤ 26
    · refine ⟨sheet128, 89, 1, 26, by omega, by omega, entry128_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e77 : b ≤ 77
    · refine ⟨sheet192, 89, 27, 77, by omega, by omega, entry192_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e145 : b ≤ 145
    · refine ⟨sheet223, 89, 78, 145, by omega, by omega, entry223_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet225, 89, 146, 490, by omega, by omega, entry225_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e38 : b ≤ 38
    · refine ⟨sheet128, 89, 1, 38, by omega, by omega, entry128_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e207 : b ≤ 207
    · refine ⟨sheet224, 89, 39, 207, by omega, by omega, entry224_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet225, 89, 208, 490, by omega, by omega, entry225_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e50 : b ≤ 50
    · refine ⟨sheet128, 89, 1, 50, by omega, by omega, entry128_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e265 : b ≤ 265
    · refine ⟨sheet224, 89, 51, 265, by omega, by omega, entry224_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet232, 89, 266, 490, by omega, by omega, entry232_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem projected3201_9 {u del} {M : P1.ModelAt 35193 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179011 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 151 ≤ M.overhead) (hhi : M.overhead ≤ 3429)
    (hl : 3201 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3429)
    (hp : Triad p 9 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 490)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 26700000000000000 := by
  by_cases b37 : a ≤ 37
  · exact schedule_count hlo hhi hl hh proof3201_9_1 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b60 : a ≤ 60
  · exact schedule_count hlo hhi hl hh proof3201_9_38 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b89 : a ≤ 89
  · exact schedule_count hlo hhi hl hh proof3201_9_61 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b140 : a ≤ 140
  · exact schedule_count hlo hhi hl hh proof3201_9_90 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b235 : a ≤ 235
  · exact schedule_count hlo hhi hl hh proof3201_9_141 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b355 : a ≤ 355
  · exact schedule_count hlo hhi hl hh proof3201_9_236 hp ha hp0 (by omega) (by omega) hs hz
  · exact schedule_count hlo hhi hl hh proof3201_9_356 hp ha hp0 (by omega) (by omega) hs hz

end Koala7039.Projection.Cases

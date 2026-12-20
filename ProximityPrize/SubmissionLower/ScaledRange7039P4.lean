import ProximityPrize.SubmissionLower.ScaledFund7039
import ProximityPrize.SubmissionLower.ScaledRows7039C1
import ProximityPrize.SubmissionLower.ScaledRows7039C2
import ProximityPrize.SubmissionLower.ScaledRows7039C3
import ProximityPrize.SubmissionLower.ScaledRows7039C4
import ProximityPrize.SubmissionLower.ScaledRows7039C6
import ProximityPrize.SubmissionLower.ScaledRows7039C7
import ProximityPrize.SubmissionLower.ScaledRows7039C8
import ProximityPrize.SubmissionLower.ScaledRows7039C9
import ProximityPrize.SubmissionLower.ScaledRows7039C10
import ProximityPrize.SubmissionLower.ScaledRows7039C11
import ProximityPrize.SubmissionLower.ScaledRows7039C12
import ProximityPrize.SubmissionLower.ScaledRows7039C13
import ProximityPrize.SubmissionLower.ScaledRows7039C14
import ProximityPrize.SubmissionLower.ScaledRows7039C16
import ProximityPrize.SubmissionLower.ScaledRows7039C17
import ProximityPrize.SubmissionLower.ScaledRows7039C18
import ProximityPrize.SubmissionLower.ScaledRows7039C19
import ProximityPrize.SubmissionLower.ScaledRows7039C20
import ProximityPrize.SubmissionLower.ScaledRows7039C21
import ProximityPrize.SubmissionLower.ScaledRows7039C22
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

theorem proof2751_11_1 : schedule 2751 2900 11 1 37 37200000000000000 ⟨3660000000000000, 73672057499998765, 12210000000000⟩ 0 1 sheet4 90 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry4_2751,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e1 : b ≤ 1
    · refine ⟨sheet4, 90, 1, 1, by omega, by omega, entry4_2751, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e8 : b ≤ 8
    · refine ⟨sheet20, 89, 2, 8, by omega, by omega, entry20_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet13, 90, 9, 9, by omega, by omega, entry13_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet21, 89, 10, 11, by omega, by omega, entry21_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e15 : b ≤ 15
    · refine ⟨sheet30, 89, 12, 15, by omega, by omega, entry30_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e20 : b ≤ 20
    · refine ⟨sheet37, 89, 16, 20, by omega, by omega, entry37_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e25 : b ≤ 25
    · refine ⟨sheet66, 89, 21, 25, by omega, by omega, entry66_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e32 : b ≤ 32
    · refine ⟨sheet88, 89, 26, 32, by omega, by omega, entry88_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet110, 89, 33, 37, by omega, by omega, entry110_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e17 : b ≤ 17
    · refine ⟨sheet20, 89, 1, 17, by omega, by omega, entry20_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet37, 89, 18, 37, by omega, by omega, entry37_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e25 : b ≤ 25
    · refine ⟨sheet20, 89, 1, 25, by omega, by omega, entry20_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet88, 89, 26, 37, by omega, by omega, entry88_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨sheet37, 89, 1, 37, by omega, by omega, entry37_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2751_11_38 : schedule 2751 2900 11 38 60 37200000000000000 ⟨3668930000000000, 70546417499998765, 212780000000000⟩ 0 1 sheet4 90 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry4_2751,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e1 : b ≤ 1
    · refine ⟨sheet20, 89, 1, 1, by omega, by omega, entry20_2751, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e8 : b ≤ 8
    · refine ⟨sheet20, 89, 2, 8, by omega, by omega, entry20_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet13, 90, 9, 9, by omega, by omega, entry13_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet21, 89, 10, 11, by omega, by omega, entry21_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e15 : b ≤ 15
    · refine ⟨sheet30, 89, 12, 15, by omega, by omega, entry30_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e20 : b ≤ 20
    · refine ⟨sheet37, 89, 16, 20, by omega, by omega, entry37_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e25 : b ≤ 25
    · refine ⟨sheet66, 89, 21, 25, by omega, by omega, entry66_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e33 : b ≤ 33
    · refine ⟨sheet88, 89, 26, 33, by omega, by omega, entry88_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e43 : b ≤ 43
    · refine ⟨sheet110, 89, 34, 43, by omega, by omega, entry110_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e51 : b ≤ 51
    · refine ⟨sheet121, 89, 44, 51, by omega, by omega, entry121_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e57 : b ≤ 57
    · refine ⟨sheet133, 89, 52, 57, by omega, by omega, entry133_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet119, 89, 58, 60, by omega, by omega, entry119_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e16 : b ≤ 16
    · refine ⟨sheet20, 89, 1, 16, by omega, by omega, entry20_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e41 : b ≤ 41
    · refine ⟨sheet37, 89, 17, 41, by omega, by omega, entry37_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet121, 89, 42, 60, by omega, by omega, entry121_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e25 : b ≤ 25
    · refine ⟨sheet20, 89, 1, 25, by omega, by omega, entry20_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet88, 89, 26, 60, by omega, by omega, entry88_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨sheet37, 89, 1, 60, by omega, by omega, entry37_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2751_11_61 : schedule 2751 2900 11 61 89 37200000000000000 ⟨3049280000000000, 58445357499998765, 425410000000000⟩ 36322200000000000 8 sheet47 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry47_2751,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e8 : b ≤ 8
    · refine ⟨sheet20, 89, 1, 8, by omega, by omega, entry20_2751, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e17 : b ≤ 17
    · refine ⟨sheet70, 89, 9, 17, by omega, by omega, entry70_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e36 : b ≤ 36
    · refine ⟨sheet114, 89, 18, 36, by omega, by omega, entry114_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e74 : b ≤ 74
    · refine ⟨sheet158, 89, 37, 74, by omega, by omega, entry158_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet180, 89, 75, 89, by omega, by omega, entry180_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e27 : b ≤ 27
    · refine ⟨sheet47, 89, 1, 27, by omega, by omega, entry47_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e71 : b ≤ 71
    · refine ⟨sheet114, 89, 28, 71, by omega, by omega, entry114_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet158, 89, 72, 89, by omega, by omega, entry158_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e41 : b ≤ 41
    · refine ⟨sheet47, 89, 1, 41, by omega, by omega, entry47_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet158, 89, 42, 89, by omega, by omega, entry158_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e54 : b ≤ 54
    · refine ⟨sheet47, 89, 1, 54, by omega, by omega, entry47_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet158, 89, 55, 89, by omega, by omega, entry158_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2751_11_90 : schedule 2751 2900 11 90 140 37200000000000000 ⟨3713290000000000, 48767627499998765, 496870000000000⟩ 29388600000000000 6 sheet45 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry45_2751,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e6 : b ≤ 6
    · refine ⟨sheet20, 89, 1, 6, by omega, by omega, entry20_2751, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e14 : b ≤ 14
    · refine ⟨sheet50, 89, 7, 14, by omega, by omega, entry50_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e34 : b ≤ 34
    · refine ⟨sheet126, 89, 15, 34, by omega, by omega, entry126_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e77 : b ≤ 77
    · refine ⟨sheet169, 89, 35, 77, by omega, by omega, entry169_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet200, 89, 78, 140, by omega, by omega, entry200_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e27 : b ≤ 27
    · refine ⟨sheet45, 89, 1, 27, by omega, by omega, entry45_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e67 : b ≤ 67
    · refine ⟨sheet126, 89, 28, 67, by omega, by omega, entry126_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet169, 89, 68, 140, by omega, by omega, entry169_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e41 : b ≤ 41
    · refine ⟨sheet50, 89, 1, 41, by omega, by omega, entry50_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet169, 89, 42, 140, by omega, by omega, entry169_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e55 : b ≤ 55
    · refine ⟨sheet50, 89, 1, 55, by omega, by omega, entry50_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet169, 89, 56, 140, by omega, by omega, entry169_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2751_11_141 : schedule 2751 2900 11 141 235 37200000000000000 ⟨3713290000000000, 40054677499998765, 442780000000000⟩ 29748900000000000 6 sheet83 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry83_2751,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e6 : b ≤ 6
    · refine ⟨sheet20, 89, 1, 6, by omega, by omega, entry20_2751, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet50, 89, 7, 11, by omega, by omega, entry50_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e16 : b ≤ 16
    · refine ⟨sheet83, 89, 12, 16, by omega, by omega, entry83_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e27 : b ≤ 27
    · refine ⟨sheet126, 89, 17, 27, by omega, by omega, entry126_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e60 : b ≤ 60
    · refine ⟨sheet166, 89, 28, 60, by omega, by omega, entry166_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e150 : b ≤ 150
    · refine ⟨sheet190, 89, 61, 150, by omega, by omega, entry190_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet220, 89, 151, 235, by omega, by omega, entry220_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e32 : b ≤ 32
    · refine ⟨sheet83, 89, 1, 32, by omega, by omega, entry83_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e117 : b ≤ 117
    · refine ⟨sheet166, 89, 33, 117, by omega, by omega, entry166_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet220, 89, 118, 235, by omega, by omega, entry220_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e48 : b ≤ 48
    · refine ⟨sheet83, 89, 1, 48, by omega, by omega, entry83_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e171 : b ≤ 171
    · refine ⟨sheet166, 89, 49, 171, by omega, by omega, entry166_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet220, 89, 172, 235, by omega, by omega, entry220_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e63 : b ≤ 63
    · refine ⟨sheet83, 89, 1, 63, by omega, by omega, entry83_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet190, 89, 64, 235, by omega, by omega, entry190_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2751_11_236 : schedule 2751 2900 11 236 355 37200000000000000 ⟨3258630000000000, 29956779999998765, 430930000000000⟩ 30761500000000000 6 sheet95 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry95_2751,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e5 : b ≤ 5
    · refine ⟨sheet20, 89, 1, 5, by omega, by omega, entry20_2751, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet64, 89, 6, 6, by omega, by omega, entry64_2751, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e13 : b ≤ 13
    · refine ⟨sheet103, 89, 7, 13, by omega, by omega, entry103_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e29 : b ≤ 29
    · refine ⟨sheet148, 89, 14, 29, by omega, by omega, entry148_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e68 : b ≤ 68
    · refine ⟨sheet184, 89, 30, 68, by omega, by omega, entry184_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e142 : b ≤ 142
    · refine ⟨sheet208, 89, 69, 142, by omega, by omega, entry208_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet217, 89, 143, 355, by omega, by omega, entry217_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e30 : b ≤ 30
    · refine ⟨sheet95, 89, 1, 30, by omega, by omega, entry95_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e131 : b ≤ 131
    · refine ⟨sheet184, 89, 31, 131, by omega, by omega, entry184_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e332 : b ≤ 332
    · refine ⟨sheet220, 89, 132, 332, by omega, by omega, entry220_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet217, 89, 333, 355, by omega, by omega, entry217_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e44 : b ≤ 44
    · refine ⟨sheet95, 89, 1, 44, by omega, by omega, entry95_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e190 : b ≤ 190
    · refine ⟨sheet184, 89, 45, 190, by omega, by omega, entry184_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet220, 89, 191, 355, by omega, by omega, entry220_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e58 : b ≤ 58
    · refine ⟨sheet95, 89, 1, 58, by omega, by omega, entry95_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet190, 89, 59, 355, by omega, by omega, entry190_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2751_11_356 : schedule 2751 2900 11 356 490 37200000000000000 ⟨3280540000000000, 13376489999998765, 442570000000000⟩ 32743400000000000 6 sheet104 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry104_2751,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e3 : b ≤ 3
    · refine ⟨sheet16, 89, 1, 3, by omega, by omega, entry16_2751, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e4 : b ≤ 4
    · refine ⟨sheet9, 91, 4, 4, by omega, by omega, entry9_2751, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet75, 89, 5, 6, by omega, by omega, entry75_2751, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e7 : b ≤ 7
    · refine ⟨sheet105, 89, 7, 7, by omega, by omega, entry105_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet112, 89, 8, 9, by omega, by omega, entry112_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e12 : b ≤ 12
    · refine ⟨sheet136, 89, 10, 12, by omega, by omega, entry136_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e13 : b ≤ 13
    · refine ⟨sheet148, 89, 13, 13, by omega, by omega, entry148_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e17 : b ≤ 17
    · refine ⟨sheet152, 89, 14, 17, by omega, by omega, entry152_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e21 : b ≤ 21
    · refine ⟨sheet171, 89, 18, 21, by omega, by omega, entry171_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e25 : b ≤ 25
    · refine ⟨sheet164, 89, 22, 25, by omega, by omega, entry164_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e30 : b ≤ 30
    · refine ⟨sheet179, 89, 26, 30, by omega, by omega, entry179_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e32 : b ≤ 32
    · refine ⟨sheet184, 89, 31, 32, by omega, by omega, entry184_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e40 : b ≤ 40
    · refine ⟨sheet174, 89, 33, 40, by omega, by omega, entry174_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e51 : b ≤ 51
    · refine ⟨sheet185, 89, 41, 51, by omega, by omega, entry185_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e62 : b ≤ 62
    · refine ⟨sheet197, 89, 52, 62, by omega, by omega, entry197_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e72 : b ≤ 72
    · refine ⟨sheet207, 89, 63, 72, by omega, by omega, entry207_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e87 : b ≤ 87
    · refine ⟨sheet214, 89, 73, 87, by omega, by omega, entry214_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e112 : b ≤ 112
    · refine ⟨sheet194, 89, 88, 112, by omega, by omega, entry194_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e188 : b ≤ 188
    · refine ⟨sheet213, 89, 113, 188, by omega, by omega, entry213_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e432 : b ≤ 432
    · refine ⟨sheet222, 89, 189, 432, by omega, by omega, entry222_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet227, 89, 433, 490, by omega, by omega, entry227_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e13 : b ≤ 13
    · refine ⟨sheet104, 89, 1, 13, by omega, by omega, entry104_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e34 : b ≤ 34
    · refine ⟨sheet152, 89, 14, 34, by omega, by omega, entry152_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e62 : b ≤ 62
    · refine ⟨sheet184, 89, 35, 62, by omega, by omega, entry184_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e136 : b ≤ 136
    · refine ⟨sheet207, 89, 63, 136, by omega, by omega, entry207_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e163 : b ≤ 163
    · refine ⟨sheet220, 89, 137, 163, by omega, by omega, entry220_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet222, 89, 164, 490, by omega, by omega, entry222_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e19 : b ≤ 19
    · refine ⟨sheet104, 89, 1, 19, by omega, by omega, entry104_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e61 : b ≤ 61
    · refine ⟨sheet171, 89, 20, 61, by omega, by omega, entry171_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e191 : b ≤ 191
    · refine ⟨sheet207, 89, 62, 191, by omega, by omega, entry207_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet222, 89, 192, 490, by omega, by omega, entry222_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e45 : b ≤ 45
    · refine ⟨sheet136, 89, 1, 45, by omega, by omega, entry136_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e178 : b ≤ 178
    · refine ⟨sheet185, 89, 46, 178, by omega, by omega, entry185_2751, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet222, 89, 179, 490, by omega, by omega, entry222_2751, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem projected2751_11 {u del} {M : P1.ModelAt 35193 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179011 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 151 ≤ M.overhead) (hhi : M.overhead ≤ 3429)
    (hl : 2751 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2900)
    (hp : Triad p 11 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 490)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 37200000000000000 := by
  by_cases b37 : a ≤ 37
  · exact schedule_count hlo hhi hl hh proof2751_11_1 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b60 : a ≤ 60
  · exact schedule_count hlo hhi hl hh proof2751_11_38 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b89 : a ≤ 89
  · exact schedule_count hlo hhi hl hh proof2751_11_61 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b140 : a ≤ 140
  · exact schedule_count hlo hhi hl hh proof2751_11_90 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b235 : a ≤ 235
  · exact schedule_count hlo hhi hl hh proof2751_11_141 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b355 : a ≤ 355
  · exact schedule_count hlo hhi hl hh proof2751_11_236 hp ha hp0 (by omega) (by omega) hs hz
  · exact schedule_count hlo hhi hl hh proof2751_11_356 hp ha hp0 (by omega) (by omega) hs hz

end Koala7039.Projection.Cases

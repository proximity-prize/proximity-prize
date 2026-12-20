import ProximityPrize.SubmissionLower.ScaledFund7039
import ProximityPrize.SubmissionLower.ScaledRows7039C1
import ProximityPrize.SubmissionLower.ScaledRows7039C2
import ProximityPrize.SubmissionLower.ScaledRows7039C3
import ProximityPrize.SubmissionLower.ScaledRows7039C5
import ProximityPrize.SubmissionLower.ScaledRows7039C6
import ProximityPrize.SubmissionLower.ScaledRows7039C7
import ProximityPrize.SubmissionLower.ScaledRows7039C8
import ProximityPrize.SubmissionLower.ScaledRows7039C9
import ProximityPrize.SubmissionLower.ScaledRows7039C10
import ProximityPrize.SubmissionLower.ScaledRows7039C11
import ProximityPrize.SubmissionLower.ScaledRows7039C12
import ProximityPrize.SubmissionLower.ScaledRows7039C13
import ProximityPrize.SubmissionLower.ScaledRows7039C16

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

theorem proof2031_9_1 : schedule 2031 2600 9 1 60 70060000000000000 ⟨14393023144531250, 74701094243866989, 1123755779296875⟩ 76812075310799246 8 sheet23 90 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry23_2031,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e5 : b ≤ 5
    · refine ⟨sheet1, 96, 1, 5, by omega, by omega, entry1_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e8 : b ≤ 8
    · refine ⟨sheet13, 93, 6, 8, by omega, by omega, entry13_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet26, 90, 9, 11, by omega, by omega, entry26_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e22 : b ≤ 22
    · refine ⟨sheet37, 89, 12, 22, by omega, by omega, entry37_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e29 : b ≤ 29
    · refine ⟨sheet44, 89, 23, 29, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet64, 89, 30, 60, by omega, by omega, entry64_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e22 : b ≤ 22
    · refine ⟨sheet23, 90, 1, 22, by omega, by omega, entry23_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e57 : b ≤ 57
    · refine ⟨sheet44, 89, 23, 57, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet64, 89, 58, 60, by omega, by omega, entry64_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e33 : b ≤ 33
    · refine ⟨sheet23, 90, 1, 33, by omega, by omega, entry23_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet37, 89, 34, 60, by omega, by omega, entry37_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e46 : b ≤ 46
    · refine ⟨sheet26, 90, 1, 46, by omega, by omega, entry26_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet37, 89, 47, 60, by omega, by omega, entry37_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_61 : schedule 2031 2600 9 61 70 70060000000000000 ⟨14393023144531250, 71718583239960739, 1226600986328125⟩ 79280360279549246 8 sheet28 90 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry28_2031,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e5 : b ≤ 5
    · refine ⟨sheet1, 96, 1, 5, by omega, by omega, entry1_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e8 : b ≤ 8
    · refine ⟨sheet13, 93, 6, 8, by omega, by omega, entry13_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet26, 90, 9, 11, by omega, by omega, entry26_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e22 : b ≤ 22
    · refine ⟨sheet37, 89, 12, 22, by omega, by omega, entry37_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e29 : b ≤ 29
    · refine ⟨sheet44, 89, 23, 29, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet64, 89, 30, 70, by omega, by omega, entry64_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e21 : b ≤ 21
    · refine ⟨sheet23, 90, 1, 21, by omega, by omega, entry23_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e57 : b ≤ 57
    · refine ⟨sheet44, 89, 22, 57, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet64, 89, 58, 70, by omega, by omega, entry64_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e32 : b ≤ 32
    · refine ⟨sheet23, 90, 1, 32, by omega, by omega, entry23_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet44, 89, 33, 70, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e45 : b ≤ 45
    · refine ⟨sheet26, 90, 1, 45, by omega, by omega, entry26_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet37, 89, 46, 70, by omega, by omega, entry37_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_71 : schedule 2031 2600 9 71 85 70060000000000000 ⟨14395085156250000, 70273222437226364, 1276369910156250⟩ 61201683928933976 8 sheet28 90 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry28_2031,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e4 : b ≤ 4
    · refine ⟨sheet1, 96, 1, 4, by omega, by omega, entry1_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e8 : b ≤ 8
    · refine ⟨sheet11, 93, 5, 8, by omega, by omega, entry11_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet26, 90, 9, 11, by omega, by omega, entry26_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e22 : b ≤ 22
    · refine ⟨sheet37, 89, 12, 22, by omega, by omega, entry37_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e29 : b ≤ 29
    · refine ⟨sheet44, 89, 23, 29, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e74 : b ≤ 74
    · refine ⟨sheet64, 89, 30, 74, by omega, by omega, entry64_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet73, 89, 75, 85, by omega, by omega, entry73_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e21 : b ≤ 21
    · refine ⟨sheet23, 90, 1, 21, by omega, by omega, entry23_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e57 : b ≤ 57
    · refine ⟨sheet44, 89, 22, 57, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet64, 89, 58, 85, by omega, by omega, entry64_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e31 : b ≤ 31
    · refine ⟨sheet23, 90, 1, 31, by omega, by omega, entry23_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet64, 89, 32, 85, by omega, by omega, entry64_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e44 : b ≤ 44
    · refine ⟨sheet26, 90, 1, 44, by omega, by omega, entry26_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet37, 89, 45, 85, by omega, by omega, entry37_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_86 : schedule 2031 2600 9 86 100 70060000000000000 ⟨14394328828125000, 81598734505612090, 775287421875000⟩ 51886988502546090 8 sheet28 90 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry28_2031,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e4 : b ≤ 4
    · refine ⟨sheet1, 96, 1, 4, by omega, by omega, entry1_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e8 : b ≤ 8
    · refine ⟨sheet11, 93, 5, 8, by omega, by omega, entry11_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e12 : b ≤ 12
    · refine ⟨sheet26, 90, 9, 12, by omega, by omega, entry26_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e22 : b ≤ 22
    · refine ⟨sheet37, 89, 13, 22, by omega, by omega, entry37_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e28 : b ≤ 28
    · refine ⟨sheet44, 89, 23, 28, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e68 : b ≤ 68
    · refine ⟨sheet70, 89, 29, 68, by omega, by omega, entry70_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet73, 89, 69, 100, by omega, by omega, entry73_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e23 : b ≤ 23
    · refine ⟨sheet23, 90, 1, 23, by omega, by omega, entry23_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e55 : b ≤ 55
    · refine ⟨sheet44, 89, 24, 55, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet64, 89, 56, 100, by omega, by omega, entry64_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e34 : b ≤ 34
    · refine ⟨sheet23, 90, 1, 34, by omega, by omega, entry23_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet64, 89, 35, 100, by omega, by omega, entry64_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e48 : b ≤ 48
    · refine ⟨sheet26, 90, 1, 48, by omega, by omega, entry26_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet44, 89, 49, 100, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_101 : schedule 2031 2600 9 101 130 70060000000000000 ⟨10811801000000000, 91145610036862090, 562275003906250⟩ 15501824046763580 4 sheet29 90 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry29_2031,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e4 : b ≤ 4
    · refine ⟨sheet3, 95, 1, 4, by omega, by omega, entry3_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e5 : b ≤ 5
    · refine ⟨sheet11, 93, 5, 5, by omega, by omega, entry11_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet13, 93, 6, 6, by omega, by omega, entry13_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e12 : b ≤ 12
    · refine ⟨sheet29, 90, 7, 12, by omega, by omega, entry29_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e22 : b ≤ 22
    · refine ⟨sheet37, 89, 13, 22, by omega, by omega, entry37_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e28 : b ≤ 28
    · refine ⟨sheet44, 89, 23, 28, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e63 : b ≤ 63
    · refine ⟨sheet70, 89, 29, 63, by omega, by omega, entry70_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet86, 89, 64, 130, by omega, by omega, entry86_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e24 : b ≤ 24
    · refine ⟨sheet23, 90, 1, 24, by omega, by omega, entry23_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e55 : b ≤ 55
    · refine ⟨sheet44, 89, 25, 55, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet86, 89, 56, 130, by omega, by omega, entry86_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e36 : b ≤ 36
    · refine ⟨sheet23, 90, 1, 36, by omega, by omega, entry23_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet64, 89, 37, 130, by omega, by omega, entry64_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e49 : b ≤ 49
    · refine ⟨sheet26, 90, 1, 49, by omega, by omega, entry26_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet64, 89, 50, 130, by omega, by omega, entry64_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_131 : schedule 2031 2600 9 131 190 70060000000000000 ⟨9192145628906250, 72126065219538230, 644795468750000⟩ 45487251754215740 6 sheet32 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry32_2031,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e3 : b ≤ 3
    · refine ⟨sheet3, 95, 1, 3, by omega, by omega, entry3_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet17, 93, 4, 6, by omega, by omega, entry17_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet29, 90, 7, 9, by omega, by omega, entry29_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e10 : b ≤ 10
    · refine ⟨sheet26, 90, 10, 10, by omega, by omega, entry26_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e12 : b ≤ 12
    · refine ⟨sheet32, 89, 11, 12, by omega, by omega, entry32_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e18 : b ≤ 18
    · refine ⟨sheet37, 89, 13, 18, by omega, by omega, entry37_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e22 : b ≤ 22
    · refine ⟨sheet44, 89, 19, 22, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e65 : b ≤ 65
    · refine ⟨sheet74, 89, 23, 65, by omega, by omega, entry74_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e115 : b ≤ 115
    · refine ⟨sheet86, 89, 66, 115, by omega, by omega, entry86_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet98, 89, 116, 190, by omega, by omega, entry98_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e24 : b ≤ 24
    · refine ⟨sheet32, 89, 1, 24, by omega, by omega, entry32_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e127 : b ≤ 127
    · refine ⟨sheet74, 89, 25, 127, by omega, by omega, entry74_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet86, 89, 128, 190, by omega, by omega, entry86_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e36 : b ≤ 36
    · refine ⟨sheet32, 89, 1, 36, by omega, by omega, entry32_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e187 : b ≤ 187
    · refine ⟨sheet74, 89, 37, 187, by omega, by omega, entry74_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet73, 89, 188, 190, by omega, by omega, entry73_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e48 : b ≤ 48
    · refine ⟨sheet32, 89, 1, 48, by omega, by omega, entry32_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet70, 89, 49, 190, by omega, by omega, entry70_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_191 : schedule 2031 2600 9 191 300 70060000000000000 ⟨5146384412109375, 67364990427671547, 824584257812500⟩ 12020110393207024 6 sheet42 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry42_2031,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e3 : b ≤ 3
    · refine ⟨sheet8, 93, 1, 3, by omega, by omega, entry8_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet17, 93, 4, 6, by omega, by omega, entry17_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e16 : b ≤ 16
    · refine ⟨sheet42, 89, 7, 16, by omega, by omega, entry42_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e21 : b ≤ 21
    · refine ⟨sheet44, 89, 17, 21, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e67 : b ≤ 67
    · refine ⟨sheet74, 89, 22, 67, by omega, by omega, entry74_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e139 : b ≤ 139
    · refine ⟨sheet86, 89, 68, 139, by omega, by omega, entry86_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet98, 89, 140, 300, by omega, by omega, entry98_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e33 : b ≤ 33
    · refine ⟨sheet42, 89, 1, 33, by omega, by omega, entry42_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e132 : b ≤ 132
    · refine ⟨sheet74, 89, 34, 132, by omega, by omega, entry74_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet98, 89, 133, 300, by omega, by omega, entry98_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e49 : b ≤ 49
    · refine ⟨sheet42, 89, 1, 49, by omega, by omega, entry42_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e194 : b ≤ 194
    · refine ⟨sheet74, 89, 50, 194, by omega, by omega, entry74_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet86, 89, 195, 300, by omega, by omega, entry86_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e65 : b ≤ 65
    · refine ⟨sheet42, 89, 1, 65, by omega, by omega, entry42_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet86, 89, 66, 300, by omega, by omega, entry86_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_301 : schedule 2031 2600 9 301 398 70060000000000000 ⟨4459165757812500, 56482993673250916, 695200605468750⟩ 34972975227705780 7 sheet59 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry59_2031,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e3 : b ≤ 3
    · refine ⟨sheet8, 93, 1, 3, by omega, by omega, entry8_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet17, 93, 4, 6, by omega, by omega, entry17_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e7 : b ≤ 7
    · refine ⟨sheet29, 90, 7, 7, by omega, by omega, entry29_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e13 : b ≤ 13
    · refine ⟨sheet42, 89, 8, 13, by omega, by omega, entry42_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e27 : b ≤ 27
    · refine ⟨sheet59, 89, 14, 27, by omega, by omega, entry59_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e50 : b ≤ 50
    · refine ⟨sheet74, 89, 28, 50, by omega, by omega, entry74_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e92 : b ≤ 92
    · refine ⟨sheet86, 89, 51, 92, by omega, by omega, entry86_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e160 : b ≤ 160
    · refine ⟨sheet98, 89, 93, 160, by omega, by omega, entry98_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet107, 89, 161, 398, by omega, by omega, entry107_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e54 : b ≤ 54
    · refine ⟨sheet59, 89, 1, 54, by omega, by omega, entry59_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e179 : b ≤ 179
    · refine ⟨sheet86, 89, 55, 179, by omega, by omega, entry86_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet107, 89, 180, 398, by omega, by omega, entry107_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e80 : b ≤ 80
    · refine ⟨sheet59, 89, 1, 80, by omega, by omega, entry59_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet98, 89, 81, 398, by omega, by omega, entry98_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e105 : b ≤ 105
    · refine ⟨sheet59, 89, 1, 105, by omega, by omega, entry59_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet98, 89, 106, 398, by omega, by omega, entry98_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem projected2031_9 {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179050 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3322)
    (hl : 2031 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2600)
    (hp : Triad p 9 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 70060000000000000 := by
  by_cases b60 : a ≤ 60
  · exact schedule_count hlo hhi hl hh proof2031_9_1 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b70 : a ≤ 70
  · exact schedule_count hlo hhi hl hh proof2031_9_61 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b85 : a ≤ 85
  · exact schedule_count hlo hhi hl hh proof2031_9_71 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b100 : a ≤ 100
  · exact schedule_count hlo hhi hl hh proof2031_9_86 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b130 : a ≤ 130
  · exact schedule_count hlo hhi hl hh proof2031_9_101 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b190 : a ≤ 190
  · exact schedule_count hlo hhi hl hh proof2031_9_131 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b300 : a ≤ 300
  · exact schedule_count hlo hhi hl hh proof2031_9_191 hp ha hp0 (by omega) (by omega) hs hz
  · exact schedule_count hlo hhi hl hh proof2031_9_301 hp ha hp0 (by omega) (by omega) hs hz

end Koala7039.Projection.Cases

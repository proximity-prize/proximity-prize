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

theorem proof2031_9_1 : schedule 2031 2600 9 1 60 67700000000000000 ⟨13323500000000000, 84592699999998995, 794810000000000⟩ 64441100000000000 6 sheet23 90 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry23_2031,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e4 : b ≤ 4
    · refine ⟨sheet1, 96, 1, 4, by omega, by omega, entry1_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet13, 93, 5, 6, by omega, by omega, entry13_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e12 : b ≤ 12
    · refine ⟨sheet26, 90, 7, 12, by omega, by omega, entry26_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e28 : b ≤ 28
    · refine ⟨sheet44, 89, 13, 28, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet64, 89, 29, 60, by omega, by omega, entry64_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e24 : b ≤ 24
    · refine ⟨sheet23, 90, 1, 24, by omega, by omega, entry23_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e57 : b ≤ 57
    · refine ⟨sheet44, 89, 25, 57, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet64, 89, 58, 60, by omega, by omega, entry64_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e36 : b ≤ 36
    · refine ⟨sheet23, 90, 1, 36, by omega, by omega, entry23_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet64, 89, 37, 60, by omega, by omega, entry64_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e49 : b ≤ 49
    · refine ⟨sheet26, 90, 1, 49, by omega, by omega, entry26_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet64, 89, 50, 60, by omega, by omega, entry64_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_61 : schedule 2031 2600 9 61 70 67700000000000000 ⟨13323500000000000, 81251099999998995, 868030000000000⟩ 64734000000000000 6 sheet28 90 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry28_2031,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e4 : b ≤ 4
    · refine ⟨sheet1, 96, 1, 4, by omega, by omega, entry1_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet13, 93, 5, 6, by omega, by omega, entry13_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e12 : b ≤ 12
    · refine ⟨sheet26, 90, 7, 12, by omega, by omega, entry26_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e28 : b ≤ 28
    · refine ⟨sheet44, 89, 13, 28, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e61 : b ≤ 61
    · refine ⟨sheet64, 89, 29, 61, by omega, by omega, entry64_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet73, 89, 62, 70, by omega, by omega, entry73_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e23 : b ≤ 23
    · refine ⟨sheet28, 90, 1, 23, by omega, by omega, entry28_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e56 : b ≤ 56
    · refine ⟨sheet44, 89, 24, 56, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet64, 89, 57, 70, by omega, by omega, entry64_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e35 : b ≤ 35
    · refine ⟨sheet28, 90, 1, 35, by omega, by omega, entry28_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet64, 89, 36, 70, by omega, by omega, entry64_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e46 : b ≤ 46
    · refine ⟨sheet28, 90, 1, 46, by omega, by omega, entry28_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet64, 89, 47, 70, by omega, by omega, entry64_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_71 : schedule 2031 2600 9 71 85 67700000000000000 ⟨13323000000000000, 81925724999998995, 911820000000000⟩ 45301400000000000 6 sheet28 90 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry28_2031,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e3 : b ≤ 3
    · refine ⟨sheet1, 96, 1, 3, by omega, by omega, entry1_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet11, 93, 4, 6, by omega, by omega, entry11_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e12 : b ≤ 12
    · refine ⟨sheet26, 90, 7, 12, by omega, by omega, entry26_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e29 : b ≤ 29
    · refine ⟨sheet44, 89, 13, 29, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e63 : b ≤ 63
    · refine ⟨sheet64, 89, 30, 63, by omega, by omega, entry64_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet73, 89, 64, 85, by omega, by omega, entry73_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e24 : b ≤ 24
    · refine ⟨sheet28, 90, 1, 24, by omega, by omega, entry28_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e57 : b ≤ 57
    · refine ⟨sheet44, 89, 25, 57, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet64, 89, 58, 85, by omega, by omega, entry64_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e16 : b ≤ 16
    · refine ⟨sheet11, 94, 1, 16, by omega, by omega, entry11_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet44, 89, 17, 85, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e21 : b ≤ 21
    · refine ⟨sheet11, 94, 1, 21, by omega, by omega, entry11_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet44, 89, 22, 85, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_86 : schedule 2031 2600 9 86 100 67700000000000000 ⟨13322300000000000, 77020499999998995, 968400000000000⟩ 45598900000000000 6 sheet28 90 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry28_2031,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e3 : b ≤ 3
    · refine ⟨sheet1, 96, 1, 3, by omega, by omega, entry1_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet11, 93, 4, 6, by omega, by omega, entry11_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet26, 90, 7, 11, by omega, by omega, entry26_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e22 : b ≤ 22
    · refine ⟨sheet37, 89, 12, 22, by omega, by omega, entry37_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e27 : b ≤ 27
    · refine ⟨sheet44, 89, 23, 27, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e75 : b ≤ 75
    · refine ⟨sheet70, 89, 28, 75, by omega, by omega, entry70_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet73, 89, 76, 100, by omega, by omega, entry73_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e10 : b ≤ 10
    · refine ⟨sheet11, 93, 1, 10, by omega, by omega, entry11_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e44 : b ≤ 44
    · refine ⟨sheet37, 89, 11, 44, by omega, by omega, entry37_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet70, 89, 45, 100, by omega, by omega, entry70_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e33 : b ≤ 33
    · refine ⟨sheet28, 90, 1, 33, by omega, by omega, entry28_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet70, 89, 34, 100, by omega, by omega, entry70_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e20 : b ≤ 20
    · refine ⟨sheet11, 94, 1, 20, by omega, by omega, entry11_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet44, 89, 21, 100, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_101 : schedule 2031 2600 9 101 130 67700000000000000 ⟨9828910000000000, 92774057499998995, 901330000000000⟩ 21639400000000000 6 sheet29 90 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry29_2031,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e4 : b ≤ 4
    · refine ⟨sheet3, 95, 1, 4, by omega, by omega, entry3_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet11, 93, 5, 6, by omega, by omega, entry11_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e13 : b ≤ 13
    · refine ⟨sheet29, 90, 7, 13, by omega, by omega, entry29_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e31 : b ≤ 31
    · refine ⟨sheet44, 89, 14, 31, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e81 : b ≤ 81
    · refine ⟨sheet70, 89, 32, 81, by omega, by omega, entry70_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet86, 89, 82, 130, by omega, by omega, entry86_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e26 : b ≤ 26
    · refine ⟨sheet29, 90, 1, 26, by omega, by omega, entry29_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e62 : b ≤ 62
    · refine ⟨sheet44, 89, 27, 62, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet86, 89, 63, 130, by omega, by omega, entry86_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e39 : b ≤ 39
    · refine ⟨sheet29, 90, 1, 39, by omega, by omega, entry29_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet70, 89, 40, 130, by omega, by omega, entry70_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e52 : b ≤ 52
    · refine ⟨sheet29, 90, 1, 52, by omega, by omega, entry29_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet86, 89, 53, 130, by omega, by omega, entry86_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_131 : schedule 2031 2600 9 131 190 67700000000000000 ⟨7447980000000000, 93718284999998995, 822050000000000⟩ 19321700000000000 6 sheet32 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry32_2031,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e2 : b ≤ 2
    · refine ⟨sheet3, 95, 1, 2, by omega, by omega, entry3_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet17, 93, 3, 6, by omega, by omega, entry17_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e12 : b ≤ 12
    · refine ⟨sheet29, 90, 7, 12, by omega, by omega, entry29_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e30 : b ≤ 30
    · refine ⟨sheet44, 89, 13, 30, by omega, by omega, entry44_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e75 : b ≤ 75
    · refine ⟨sheet70, 89, 31, 75, by omega, by omega, entry70_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet86, 89, 76, 190, by omega, by omega, entry86_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e35 : b ≤ 35
    · refine ⟨sheet32, 89, 1, 35, by omega, by omega, entry32_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e147 : b ≤ 147
    · refine ⟨sheet70, 89, 36, 147, by omega, by omega, entry70_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet86, 89, 148, 190, by omega, by omega, entry86_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e52 : b ≤ 52
    · refine ⟨sheet32, 89, 1, 52, by omega, by omega, entry32_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet86, 89, 53, 190, by omega, by omega, entry86_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e69 : b ≤ 69
    · refine ⟨sheet32, 89, 1, 69, by omega, by omega, entry32_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet86, 89, 70, 190, by omega, by omega, entry86_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_191 : schedule 2031 2600 9 191 300 67700000000000000 ⟨3986910000000000, 82067407499998995, 810340000000000⟩ 37850900000000000 6 sheet42 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry42_2031,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e5 : b ≤ 5
    · refine ⟨sheet8, 93, 1, 5, by omega, by omega, entry8_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet17, 93, 6, 6, by omega, by omega, entry17_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e20 : b ≤ 20
    · refine ⟨sheet42, 89, 7, 20, by omega, by omega, entry42_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e80 : b ≤ 80
    · refine ⟨sheet74, 89, 21, 80, by omega, by omega, entry74_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet98, 89, 81, 300, by omega, by omega, entry98_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e40 : b ≤ 40
    · refine ⟨sheet42, 89, 1, 40, by omega, by omega, entry42_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e157 : b ≤ 157
    · refine ⟨sheet74, 89, 41, 157, by omega, by omega, entry74_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet98, 89, 158, 300, by omega, by omega, entry98_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e60 : b ≤ 60
    · refine ⟨sheet42, 89, 1, 60, by omega, by omega, entry42_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet86, 89, 61, 300, by omega, by omega, entry86_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e79 : b ≤ 79
    · refine ⟨sheet42, 89, 1, 79, by omega, by omega, entry42_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet98, 89, 80, 300, by omega, by omega, entry98_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_301 : schedule 2031 2600 9 301 398 67700000000000000 ⟨3304520000000000, 73540119999998995, 772110000000000⟩ 19362900000000000 9 sheet59 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry59_2031,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e2 : b ≤ 2
    · refine ⟨sheet8, 93, 1, 2, by omega, by omega, entry8_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e7 : b ≤ 7
    · refine ⟨sheet17, 93, 3, 7, by omega, by omega, entry17_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet42, 89, 8, 9, by omega, by omega, entry42_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e17 : b ≤ 17
    · refine ⟨sheet42, 89, 10, 17, by omega, by omega, entry42_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e38 : b ≤ 38
    · refine ⟨sheet59, 89, 18, 38, by omega, by omega, entry59_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e68 : b ≤ 68
    · refine ⟨sheet74, 89, 39, 68, by omega, by omega, entry74_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e260 : b ≤ 260
    · refine ⟨sheet98, 89, 69, 260, by omega, by omega, entry98_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet107, 89, 261, 398, by omega, by omega, entry107_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e75 : b ≤ 75
    · refine ⟨sheet59, 89, 1, 75, by omega, by omega, entry59_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet98, 89, 76, 398, by omega, by omega, entry98_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e110 : b ≤ 110
    · refine ⟨sheet59, 89, 1, 110, by omega, by omega, entry59_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet98, 89, 111, 398, by omega, by omega, entry98_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e145 : b ≤ 145
    · refine ⟨sheet59, 89, 1, 145, by omega, by omega, entry59_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet107, 89, 146, 398, by omega, by omega, entry107_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem projected2031_9 {u del} {M : P1.ModelAt 35095 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179060 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : 2031 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2600)
    (hp : Triad p 9 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 67700000000000000 := by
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

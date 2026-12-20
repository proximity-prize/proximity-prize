import ProximityPrize.SubmissionLower.ScaledFund7039
import ProximityPrize.SubmissionLower.ScaledRows7039C1
import ProximityPrize.SubmissionLower.ScaledRows7039C3
import ProximityPrize.SubmissionLower.ScaledRows7039C4
import ProximityPrize.SubmissionLower.ScaledRows7039C5
import ProximityPrize.SubmissionLower.ScaledRows7039C6
import ProximityPrize.SubmissionLower.ScaledRows7039C7
import ProximityPrize.SubmissionLower.ScaledRows7039C8
import ProximityPrize.SubmissionLower.ScaledRows7039C9
import ProximityPrize.SubmissionLower.ScaledRows7039C10
import ProximityPrize.SubmissionLower.ScaledRows7039C12
import ProximityPrize.SubmissionLower.ScaledRows7039C14
import ProximityPrize.SubmissionLower.ScaledRows7039C15
import ProximityPrize.SubmissionLower.ScaledRows7039C16

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

theorem proof2901_8_1 : schedule 2901 3349 8 1 60 37090000000000000 ⟨11343600000000000, 33889724999998995, 216750000000000⟩ 52182100000000000 9 sheet47 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry47_2901,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e4 : b ≤ 4
    · refine ⟨sheet5, 92, 1, 4, by omega, by omega, entry5_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet12, 92, 5, 6, by omega, by omega, entry12_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet22, 89, 7, 9, by omega, by omega, entry22_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e10 : b ≤ 10
    · refine ⟨sheet35, 89, 10, 10, by omega, by omega, entry35_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e12 : b ≤ 12
    · refine ⟨sheet41, 89, 11, 12, by omega, by omega, entry41_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e15 : b ≤ 15
    · refine ⟨sheet51, 89, 13, 15, by omega, by omega, entry51_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e18 : b ≤ 18
    · refine ⟨sheet56, 89, 16, 18, by omega, by omega, entry56_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e24 : b ≤ 24
    · refine ⟨sheet63, 89, 19, 24, by omega, by omega, entry63_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e32 : b ≤ 32
    · refine ⟨sheet69, 89, 25, 32, by omega, by omega, entry69_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e40 : b ≤ 40
    · refine ⟨sheet76, 89, 33, 40, by omega, by omega, entry76_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e46 : b ≤ 46
    · refine ⟨sheet85, 89, 41, 46, by omega, by omega, entry85_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e53 : b ≤ 53
    · refine ⟨sheet84, 89, 47, 53, by omega, by omega, entry84_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e59 : b ≤ 59
    · refine ⟨sheet90, 89, 54, 59, by omega, by omega, entry90_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet95, 89, 60, 60, by omega, by omega, entry95_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e18 : b ≤ 18
    · refine ⟨sheet47, 89, 1, 18, by omega, by omega, entry47_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e48 : b ≤ 48
    · refine ⟨sheet63, 89, 19, 48, by omega, by omega, entry63_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet84, 89, 49, 60, by omega, by omega, entry84_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e27 : b ≤ 27
    · refine ⟨sheet47, 89, 1, 27, by omega, by omega, entry47_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet69, 89, 28, 60, by omega, by omega, entry69_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨sheet56, 89, 1, 60, by omega, by omega, entry56_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_8_61 : schedule 2901 3349 8 61 70 37090000000000000 ⟨11343600000000000, 32580124999998995, 257660000000000⟩ 52389300000000000 9 sheet47 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry47_2901,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e4 : b ≤ 4
    · refine ⟨sheet5, 92, 1, 4, by omega, by omega, entry5_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet12, 92, 5, 6, by omega, by omega, entry12_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet22, 89, 7, 9, by omega, by omega, entry22_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e10 : b ≤ 10
    · refine ⟨sheet35, 89, 10, 10, by omega, by omega, entry35_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e12 : b ≤ 12
    · refine ⟨sheet41, 89, 11, 12, by omega, by omega, entry41_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e15 : b ≤ 15
    · refine ⟨sheet51, 89, 13, 15, by omega, by omega, entry51_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e18 : b ≤ 18
    · refine ⟨sheet56, 89, 16, 18, by omega, by omega, entry56_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e24 : b ≤ 24
    · refine ⟨sheet63, 89, 19, 24, by omega, by omega, entry63_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e32 : b ≤ 32
    · refine ⟨sheet69, 89, 25, 32, by omega, by omega, entry69_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e41 : b ≤ 41
    · refine ⟨sheet76, 89, 33, 41, by omega, by omega, entry76_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e46 : b ≤ 46
    · refine ⟨sheet85, 89, 42, 46, by omega, by omega, entry85_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e54 : b ≤ 54
    · refine ⟨sheet84, 89, 47, 54, by omega, by omega, entry84_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e61 : b ≤ 61
    · refine ⟨sheet90, 89, 55, 61, by omega, by omega, entry90_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e63 : b ≤ 63
    · refine ⟨sheet95, 89, 62, 63, by omega, by omega, entry95_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e66 : b ≤ 66
    · refine ⟨sheet94, 89, 64, 66, by omega, by omega, entry94_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e67 : b ≤ 67
    · refine ⟨sheet97, 89, 67, 67, by omega, by omega, entry97_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet89, 89, 68, 70, by omega, by omega, entry89_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e17 : b ≤ 17
    · refine ⟨sheet47, 89, 1, 17, by omega, by omega, entry47_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e36 : b ≤ 36
    · refine ⟨sheet56, 89, 18, 36, by omega, by omega, entry56_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet76, 89, 37, 70, by omega, by omega, entry76_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e26 : b ≤ 26
    · refine ⟨sheet47, 89, 1, 26, by omega, by omega, entry47_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet69, 89, 27, 70, by omega, by omega, entry69_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨sheet56, 89, 1, 70, by omega, by omega, entry56_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_8_71 : schedule 2901 3349 8 71 85 37090000000000000 ⟨11133300000000000, 33679737499998995, 304830000000000⟩ 43271000000000000 9 sheet47 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry47_2901,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e3 : b ≤ 3
    · refine ⟨sheet5, 92, 1, 3, by omega, by omega, entry5_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet15, 92, 4, 6, by omega, by omega, entry15_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet24, 89, 7, 9, by omega, by omega, entry24_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e10 : b ≤ 10
    · refine ⟨sheet35, 89, 10, 10, by omega, by omega, entry35_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e12 : b ≤ 12
    · refine ⟨sheet41, 89, 11, 12, by omega, by omega, entry41_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e15 : b ≤ 15
    · refine ⟨sheet51, 89, 13, 15, by omega, by omega, entry51_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e19 : b ≤ 19
    · refine ⟨sheet56, 89, 16, 19, by omega, by omega, entry56_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e25 : b ≤ 25
    · refine ⟨sheet63, 89, 20, 25, by omega, by omega, entry63_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e34 : b ≤ 34
    · refine ⟨sheet69, 89, 26, 34, by omega, by omega, entry69_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e44 : b ≤ 44
    · refine ⟨sheet76, 89, 35, 44, by omega, by omega, entry76_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e50 : b ≤ 50
    · refine ⟨sheet85, 89, 45, 50, by omega, by omega, entry85_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e59 : b ≤ 59
    · refine ⟨sheet84, 89, 51, 59, by omega, by omega, entry84_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e70 : b ≤ 70
    · refine ⟨sheet95, 89, 60, 70, by omega, by omega, entry95_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e78 : b ≤ 78
    · refine ⟨sheet89, 89, 71, 78, by omega, by omega, entry89_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet92, 89, 79, 85, by omega, by omega, entry92_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e18 : b ≤ 18
    · refine ⟨sheet47, 89, 1, 18, by omega, by omega, entry47_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e50 : b ≤ 50
    · refine ⟨sheet63, 89, 19, 50, by omega, by omega, entry63_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet84, 89, 51, 85, by omega, by omega, entry84_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e28 : b ≤ 28
    · refine ⟨sheet47, 89, 1, 28, by omega, by omega, entry47_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet69, 89, 29, 85, by omega, by omega, entry69_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e75 : b ≤ 75
    · refine ⟨sheet56, 89, 1, 75, by omega, by omega, entry56_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet89, 89, 76, 85, by omega, by omega, entry89_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_8_86 : schedule 2901 3349 8 86 100 37090000000000000 ⟨11133300000000000, 33303874999998995, 275910000000000⟩ 43094000000000000 9 sheet47 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry47_2901,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e3 : b ≤ 3
    · refine ⟨sheet4, 92, 1, 3, by omega, by omega, entry4_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet15, 92, 4, 6, by omega, by omega, entry15_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet24, 89, 7, 9, by omega, by omega, entry24_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e10 : b ≤ 10
    · refine ⟨sheet35, 89, 10, 10, by omega, by omega, entry35_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e12 : b ≤ 12
    · refine ⟨sheet41, 89, 11, 12, by omega, by omega, entry41_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e15 : b ≤ 15
    · refine ⟨sheet51, 89, 13, 15, by omega, by omega, entry51_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e19 : b ≤ 19
    · refine ⟨sheet56, 89, 16, 19, by omega, by omega, entry56_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e24 : b ≤ 24
    · refine ⟨sheet63, 89, 20, 24, by omega, by omega, entry63_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e33 : b ≤ 33
    · refine ⟨sheet69, 89, 25, 33, by omega, by omega, entry69_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e42 : b ≤ 42
    · refine ⟨sheet76, 89, 34, 42, by omega, by omega, entry76_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet112, 89, 43, 100, by omega, by omega, entry112_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e18 : b ≤ 18
    · refine ⟨sheet47, 89, 1, 18, by omega, by omega, entry47_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e49 : b ≤ 49
    · refine ⟨sheet63, 89, 19, 49, by omega, by omega, entry63_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet112, 89, 50, 100, by omega, by omega, entry112_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e11 : b ≤ 11
    · refine ⟨sheet24, 90, 1, 11, by omega, by omega, entry24_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e36 : b ≤ 36
    · refine ⟨sheet41, 89, 12, 36, by omega, by omega, entry41_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet76, 89, 37, 100, by omega, by omega, entry76_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e73 : b ≤ 73
    · refine ⟨sheet56, 89, 1, 73, by omega, by omega, entry56_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet112, 89, 74, 100, by omega, by omega, entry112_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_8_101 : schedule 2901 3349 8 101 130 37090000000000000 ⟨10109310000000000, 33193962499998995, 310870000000000⟩ 46071400000000000 7 sheet39 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry39_2901,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e3 : b ≤ 3
    · refine ⟨sheet6, 93, 1, 3, by omega, by omega, entry6_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet15, 92, 4, 6, by omega, by omega, entry15_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e7 : b ≤ 7
    · refine ⟨sheet24, 89, 7, 7, by omega, by omega, entry24_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e14 : b ≤ 14
    · refine ⟨sheet58, 89, 8, 14, by omega, by omega, entry58_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e15 : b ≤ 15
    · refine ⟨sheet51, 89, 15, 15, by omega, by omega, entry51_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e18 : b ≤ 18
    · refine ⟨sheet56, 89, 16, 18, by omega, by omega, entry56_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e24 : b ≤ 24
    · refine ⟨sheet63, 89, 19, 24, by omega, by omega, entry63_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e33 : b ≤ 33
    · refine ⟨sheet69, 89, 25, 33, by omega, by omega, entry69_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e42 : b ≤ 42
    · refine ⟨sheet76, 89, 34, 42, by omega, by omega, entry76_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e108 : b ≤ 108
    · refine ⟨sheet112, 89, 43, 108, by omega, by omega, entry112_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet111, 89, 109, 130, by omega, by omega, entry111_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e7 : b ≤ 7
    · refine ⟨sheet24, 90, 1, 7, by omega, by omega, entry24_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e28 : b ≤ 28
    · refine ⟨sheet58, 89, 8, 28, by omega, by omega, entry58_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e65 : b ≤ 65
    · refine ⟨sheet69, 89, 29, 65, by omega, by omega, entry69_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet111, 89, 66, 130, by omega, by omega, entry111_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e11 : b ≤ 11
    · refine ⟨sheet24, 90, 1, 11, by omega, by omega, entry24_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e42 : b ≤ 42
    · refine ⟨sheet58, 89, 12, 42, by omega, by omega, entry58_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet112, 89, 43, 130, by omega, by omega, entry112_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e55 : b ≤ 55
    · refine ⟨sheet58, 89, 1, 55, by omega, by omega, entry58_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet111, 89, 56, 130, by omega, by omega, entry111_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_8_131 : schedule 2901 3349 8 131 190 37090000000000000 ⟨7459520000000000, 39406899999998995, 387120000000000⟩ 27826800000000000 5 sheet49 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry49_2901,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e3 : b ≤ 3
    · refine ⟨sheet14, 92, 1, 3, by omega, by omega, entry14_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e5 : b ≤ 5
    · refine ⟨sheet15, 92, 4, 5, by omega, by omega, entry15_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e7 : b ≤ 7
    · refine ⟨sheet33, 89, 6, 7, by omega, by omega, entry33_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e16 : b ≤ 16
    · refine ⟨sheet58, 89, 8, 16, by omega, by omega, entry58_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e21 : b ≤ 21
    · refine ⟨sheet56, 89, 17, 21, by omega, by omega, entry56_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e28 : b ≤ 28
    · refine ⟨sheet63, 89, 22, 28, by omega, by omega, entry63_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e38 : b ≤ 38
    · refine ⟨sheet69, 89, 29, 38, by omega, by omega, entry69_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e50 : b ≤ 50
    · refine ⟨sheet76, 89, 39, 50, by omega, by omega, entry76_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet111, 89, 51, 190, by omega, by omega, entry111_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e21 : b ≤ 21
    · refine ⟨sheet49, 89, 1, 21, by omega, by omega, entry49_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e55 : b ≤ 55
    · refine ⟨sheet63, 89, 22, 55, by omega, by omega, entry63_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet111, 89, 56, 190, by omega, by omega, entry111_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e32 : b ≤ 32
    · refine ⟨sheet49, 89, 1, 32, by omega, by omega, entry49_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e47 : b ≤ 47
    · refine ⟨sheet58, 89, 33, 47, by omega, by omega, entry58_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet112, 89, 48, 190, by omega, by omega, entry112_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e62 : b ≤ 62
    · refine ⟨sheet58, 89, 1, 62, by omega, by omega, entry58_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet111, 89, 63, 190, by omega, by omega, entry111_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_8_191 : schedule 2901 3349 8 191 300 37090000000000000 ⟨5283400000000000, 38009449999998995, 383190000000000⟩ 24654200000000000 9 sheet67 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry67_2901,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e5 : b ≤ 5
    · refine ⟨sheet19, 91, 1, 5, by omega, by omega, entry19_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet33, 89, 6, 9, by omega, by omega, entry33_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e29 : b ≤ 29
    · refine ⟨sheet67, 89, 10, 29, by omega, by omega, entry67_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e35 : b ≤ 35
    · refine ⟨sheet69, 89, 30, 35, by omega, by omega, entry69_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e46 : b ≤ 46
    · refine ⟨sheet76, 89, 36, 46, by omega, by omega, entry76_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e133 : b ≤ 133
    · refine ⟨sheet112, 89, 47, 133, by omega, by omega, entry112_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet120, 89, 134, 300, by omega, by omega, entry120_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e57 : b ≤ 57
    · refine ⟨sheet67, 89, 1, 57, by omega, by omega, entry67_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet111, 89, 58, 300, by omega, by omega, entry111_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e85 : b ≤ 85
    · refine ⟨sheet67, 89, 1, 85, by omega, by omega, entry67_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet120, 89, 86, 300, by omega, by omega, entry120_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e111 : b ≤ 111
    · refine ⟨sheet67, 89, 1, 111, by omega, by omega, entry67_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet120, 89, 112, 300, by omega, by omega, entry120_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_8_301 : schedule 2901 3349 8 301 398 37090000000000000 ⟨3735540000000000, 38158394999998995, 371840000000000⟩ 14241000000000000 12 sheet79 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry79_2901,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e6 : b ≤ 6
    · refine ⟨sheet25, 89, 1, 6, by omega, by omega, entry25_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet33, 89, 7, 9, by omega, by omega, entry33_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e12 : b ≤ 12
    · refine ⟨sheet67, 89, 10, 12, by omega, by omega, entry67_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e27 : b ≤ 27
    · refine ⟨sheet67, 89, 13, 27, by omega, by omega, entry67_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e45 : b ≤ 45
    · refine ⟨sheet79, 89, 28, 45, by omega, by omega, entry79_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e124 : b ≤ 124
    · refine ⟨sheet112, 89, 46, 124, by omega, by omega, entry112_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet119, 89, 125, 398, by omega, by omega, entry119_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e88 : b ≤ 88
    · refine ⟨sheet79, 89, 1, 88, by omega, by omega, entry79_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet120, 89, 89, 398, by omega, by omega, entry120_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e130 : b ≤ 130
    · refine ⟨sheet79, 89, 1, 130, by omega, by omega, entry79_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet119, 89, 131, 398, by omega, by omega, entry119_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e170 : b ≤ 170
    · refine ⟨sheet79, 89, 1, 170, by omega, by omega, entry79_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet119, 89, 171, 398, by omega, by omega, entry119_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem projected2901_8 {u del} {M : P1.ModelAt 35095 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179060 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : 2901 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3349)
    (hp : Triad p 8 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 37090000000000000 := by
  by_cases b60 : a ≤ 60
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

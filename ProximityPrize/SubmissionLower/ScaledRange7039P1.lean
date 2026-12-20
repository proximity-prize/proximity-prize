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

theorem proof2901_9_1 : schedule 2901 3349 9 1 60 41060000000000000 ⟨11309600000000000, 37161374999998995, 232750000000000⟩ 55726300000000000 9 sheet47 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry47_2901,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e4 : b ≤ 4
    · refine ⟨sheet5, 92, 1, 4, by omega, by omega, entry5_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet12, 93, 5, 6, by omega, by omega, entry12_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet22, 90, 7, 9, by omega, by omega, entry22_2901, by decide +kernel, ?_⟩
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
    by_cases e59 : b ≤ 59
    · refine ⟨sheet90, 89, 55, 59, by omega, by omega, entry90_2901, by decide +kernel, ?_⟩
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

theorem proof2901_9_61 : schedule 2901 3349 9 61 70 41060000000000000 ⟨11309600000000000, 35911424999998995, 268380000000000⟩ 55904500000000000 9 sheet47 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry47_2901,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e4 : b ≤ 4
    · refine ⟨sheet5, 92, 1, 4, by omega, by omega, entry5_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet12, 93, 5, 6, by omega, by omega, entry12_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet22, 90, 7, 9, by omega, by omega, entry22_2901, by decide +kernel, ?_⟩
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
  · by_cases e18 : b ≤ 18
    · refine ⟨sheet47, 89, 1, 18, by omega, by omega, entry47_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e48 : b ≤ 48
    · refine ⟨sheet63, 89, 19, 48, by omega, by omega, entry63_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet84, 89, 49, 70, by omega, by omega, entry84_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e26 : b ≤ 26
    · refine ⟨sheet47, 89, 1, 26, by omega, by omega, entry47_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet69, 89, 27, 70, by omega, by omega, entry69_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨sheet56, 89, 1, 70, by omega, by omega, entry56_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_9_71 : schedule 2901 3349 9 71 85 41060000000000000 ⟨11309600000000000, 36627499999998995, 321720000000000⟩ 44480600000000000 9 sheet47 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry47_2901,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e3 : b ≤ 3
    · refine ⟨sheet5, 92, 1, 3, by omega, by omega, entry5_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e5 : b ≤ 5
    · refine ⟨sheet15, 93, 4, 5, by omega, by omega, entry15_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet24, 90, 6, 9, by omega, by omega, entry24_2901, by decide +kernel, ?_⟩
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
    by_cases e69 : b ≤ 69
    · refine ⟨sheet95, 89, 60, 69, by omega, by omega, entry95_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e78 : b ≤ 78
    · refine ⟨sheet89, 89, 70, 78, by omega, by omega, entry89_2901, by decide +kernel, ?_⟩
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

theorem proof2901_9_86 : schedule 2901 3349 9 86 100 41060000000000000 ⟨11309600000000000, 35900174999998995, 303640000000000⟩ 44372100000000000 9 sheet47 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry47_2901,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e3 : b ≤ 3
    · refine ⟨sheet5, 92, 1, 3, by omega, by omega, entry5_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e5 : b ≤ 5
    · refine ⟨sheet15, 93, 4, 5, by omega, by omega, entry15_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet24, 90, 6, 9, by omega, by omega, entry24_2901, by decide +kernel, ?_⟩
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

theorem proof2901_9_101 : schedule 2901 3349 9 101 130 41060000000000000 ⟨10109310000000000, 36438082499998995, 335050000000000⟩ 49432900000000000 7 sheet39 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry39_2901,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e3 : b ≤ 3
    · refine ⟨sheet6, 93, 1, 3, by omega, by omega, entry6_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet15, 93, 4, 6, by omega, by omega, entry15_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e7 : b ≤ 7
    · refine ⟨sheet24, 90, 7, 7, by omega, by omega, entry24_2901, by decide +kernel, ?_⟩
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
    by_cases e43 : b ≤ 43
    · refine ⟨sheet76, 89, 34, 43, by omega, by omega, entry76_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e107 : b ≤ 107
    · refine ⟨sheet112, 89, 44, 107, by omega, by omega, entry112_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet111, 89, 108, 130, by omega, by omega, entry111_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e18 : b ≤ 18
    · refine ⟨sheet47, 89, 1, 18, by omega, by omega, entry47_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e49 : b ≤ 49
    · refine ⟨sheet63, 89, 19, 49, by omega, by omega, entry63_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet111, 89, 50, 130, by omega, by omega, entry111_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e11 : b ≤ 11
    · refine ⟨sheet24, 90, 1, 11, by omega, by omega, entry24_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e41 : b ≤ 41
    · refine ⟨sheet58, 89, 12, 41, by omega, by omega, entry58_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet112, 89, 42, 130, by omega, by omega, entry112_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e54 : b ≤ 54
    · refine ⟨sheet58, 89, 1, 54, by omega, by omega, entry58_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet111, 89, 55, 130, by omega, by omega, entry111_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_9_131 : schedule 2901 3349 9 131 190 41060000000000000 ⟨7590020000000000, 43322689999998995, 417660000000000⟩ 28923500000000000 5 sheet49 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry49_2901,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e3 : b ≤ 3
    · refine ⟨sheet14, 92, 1, 3, by omega, by omega, entry14_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e4 : b ≤ 4
    · refine ⟨sheet15, 93, 4, 4, by omega, by omega, entry15_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e5 : b ≤ 5
    · refine ⟨sheet33, 89, 5, 5, by omega, by omega, entry33_2901, by decide +kernel, ?_⟩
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
    by_cases e39 : b ≤ 39
    · refine ⟨sheet69, 89, 29, 39, by omega, by omega, entry69_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e52 : b ≤ 52
    · refine ⟨sheet76, 89, 40, 52, by omega, by omega, entry76_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet111, 89, 53, 190, by omega, by omega, entry111_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e22 : b ≤ 22
    · refine ⟨sheet49, 89, 1, 22, by omega, by omega, entry49_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e56 : b ≤ 56
    · refine ⟨sheet63, 89, 23, 56, by omega, by omega, entry63_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet111, 89, 57, 190, by omega, by omega, entry111_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e33 : b ≤ 33
    · refine ⟨sheet49, 89, 1, 33, by omega, by omega, entry49_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e47 : b ≤ 47
    · refine ⟨sheet58, 89, 34, 47, by omega, by omega, entry58_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet112, 89, 48, 190, by omega, by omega, entry112_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e62 : b ≤ 62
    · refine ⟨sheet58, 89, 1, 62, by omega, by omega, entry58_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet111, 89, 63, 190, by omega, by omega, entry111_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_9_191 : schedule 2901 3349 9 191 300 41060000000000000 ⟨5283400000000000, 42815074999998995, 410390000000000⟩ 26404900000000000 9 sheet67 89 := by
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
    by_cases e30 : b ≤ 30
    · refine ⟨sheet67, 89, 10, 30, by omega, by omega, entry67_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e36 : b ≤ 36
    · refine ⟨sheet69, 89, 31, 36, by omega, by omega, entry69_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e48 : b ≤ 48
    · refine ⟨sheet76, 89, 37, 48, by omega, by omega, entry76_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e211 : b ≤ 211
    · refine ⟨sheet111, 89, 49, 211, by omega, by omega, entry111_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet120, 89, 212, 300, by omega, by omega, entry120_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e59 : b ≤ 59
    · refine ⟨sheet67, 89, 1, 59, by omega, by omega, entry67_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet111, 89, 60, 300, by omega, by omega, entry111_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e88 : b ≤ 88
    · refine ⟨sheet67, 89, 1, 88, by omega, by omega, entry67_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet120, 89, 89, 300, by omega, by omega, entry120_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e115 : b ≤ 115
    · refine ⟨sheet67, 89, 1, 115, by omega, by omega, entry67_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet120, 89, 116, 300, by omega, by omega, entry120_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_9_301 : schedule 2901 3349 9 301 398 41060000000000000 ⟨3682930000000000, 43272732499998995, 397970000000000⟩ 16507200000000000 12 sheet79 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry79_2901,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e6 : b ≤ 6
    · refine ⟨sheet25, 90, 1, 6, by omega, by omega, entry25_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e10 : b ≤ 10
    · refine ⟨sheet33, 89, 7, 10, by omega, by omega, entry33_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e12 : b ≤ 12
    · refine ⟨sheet67, 89, 11, 12, by omega, by omega, entry67_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e29 : b ≤ 29
    · refine ⟨sheet67, 89, 13, 29, by omega, by omega, entry67_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e47 : b ≤ 47
    · refine ⟨sheet79, 89, 30, 47, by omega, by omega, entry79_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e128 : b ≤ 128
    · refine ⟨sheet112, 89, 48, 128, by omega, by omega, entry112_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet119, 89, 129, 398, by omega, by omega, entry119_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e93 : b ≤ 93
    · refine ⟨sheet79, 89, 1, 93, by omega, by omega, entry79_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet120, 89, 94, 398, by omega, by omega, entry120_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e137 : b ≤ 137
    · refine ⟨sheet79, 89, 1, 137, by omega, by omega, entry79_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet119, 89, 138, 398, by omega, by omega, entry119_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e179 : b ≤ 179
    · refine ⟨sheet79, 89, 1, 179, by omega, by omega, entry79_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet119, 89, 180, 398, by omega, by omega, entry119_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem projected2901_9 {u del} {M : P1.ModelAt 35095 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179060 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : 2901 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3349)
    (hp : Triad p 9 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 41060000000000000 := by
  by_cases b60 : a ≤ 60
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

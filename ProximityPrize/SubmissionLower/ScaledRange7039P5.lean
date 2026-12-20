import ProximityPrize.SubmissionLower.ScaledFund7039
import ProximityPrize.SubmissionLower.ScaledRows7039C2
import ProximityPrize.SubmissionLower.ScaledRows7039C3
import ProximityPrize.SubmissionLower.ScaledRows7039C4
import ProximityPrize.SubmissionLower.ScaledRows7039C5
import ProximityPrize.SubmissionLower.ScaledRows7039C6
import ProximityPrize.SubmissionLower.ScaledRows7039C7
import ProximityPrize.SubmissionLower.ScaledRows7039C8
import ProximityPrize.SubmissionLower.ScaledRows7039C9
import ProximityPrize.SubmissionLower.ScaledRows7039C10
import ProximityPrize.SubmissionLower.ScaledRows7039C11
import ProximityPrize.SubmissionLower.ScaledRows7039C13
import ProximityPrize.SubmissionLower.ScaledRows7039C14
import ProximityPrize.SubmissionLower.ScaledRows7039C16
import ProximityPrize.SubmissionLower.ScaledRows7039C18
import ProximityPrize.SubmissionLower.ScaledRows7039C20
import ProximityPrize.SubmissionLower.ScaledRows7039C21
import ProximityPrize.SubmissionLower.ScaledRows7039C22
import ProximityPrize.SubmissionLower.ScaledRows7039C23
import ProximityPrize.SubmissionLower.ScaledRows7039C24
import ProximityPrize.SubmissionLower.ScaledRows7039C25
import ProximityPrize.SubmissionLower.ScaledRows7039C26
import ProximityPrize.SubmissionLower.ScaledRows7039C27
import ProximityPrize.SubmissionLower.ScaledRows7039C28

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

theorem proof2901_11_1 : schedule 2901 3200 11 1 37 36500000000000000 ⟨3467490000000000, 72932734999998765, 12210000000000⟩ 0 1 sheet7 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry7_2901,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e1 : b ≤ 1
    · refine ⟨sheet7, 89, 1, 1, by omega, by omega, entry7_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet23, 89, 2, 9, by omega, by omega, entry23_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet24, 89, 10, 11, by omega, by omega, entry24_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e14 : b ≤ 14
    · refine ⟨sheet28, 89, 12, 14, by omega, by omega, entry28_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e20 : b ≤ 20
    · refine ⟨sheet39, 89, 15, 20, by omega, by omega, entry39_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e27 : b ≤ 27
    · refine ⟨sheet81, 89, 21, 27, by omega, by omega, entry81_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet100, 89, 28, 37, by omega, by omega, entry100_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e19 : b ≤ 19
    · refine ⟨sheet23, 89, 1, 19, by omega, by omega, entry23_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet81, 89, 20, 37, by omega, by omega, entry81_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e28 : b ≤ 28
    · refine ⟨sheet23, 89, 1, 28, by omega, by omega, entry23_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet100, 89, 29, 37, by omega, by omega, entry100_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨sheet39, 89, 1, 37, by omega, by omega, entry39_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_11_38 : schedule 2901 3200 11 38 60 36500000000000000 ⟨3472980000000000, 71213404999998765, 120230000000000⟩ 0 1 sheet7 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry7_2901,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e1 : b ≤ 1
    · refine ⟨sheet23, 89, 1, 1, by omega, by omega, entry23_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet23, 89, 2, 9, by omega, by omega, entry23_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet24, 89, 10, 11, by omega, by omega, entry24_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e14 : b ≤ 14
    · refine ⟨sheet28, 89, 12, 14, by omega, by omega, entry28_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e20 : b ≤ 20
    · refine ⟨sheet39, 89, 15, 20, by omega, by omega, entry39_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e27 : b ≤ 27
    · refine ⟨sheet81, 89, 21, 27, by omega, by omega, entry81_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e38 : b ≤ 38
    · refine ⟨sheet100, 89, 28, 38, by omega, by omega, entry100_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e49 : b ≤ 49
    · refine ⟨sheet120, 89, 39, 49, by omega, by omega, entry120_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet130, 89, 50, 60, by omega, by omega, entry130_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e18 : b ≤ 18
    · refine ⟨sheet23, 89, 1, 18, by omega, by omega, entry23_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e54 : b ≤ 54
    · refine ⟨sheet81, 89, 19, 54, by omega, by omega, entry81_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet130, 89, 55, 60, by omega, by omega, entry130_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e28 : b ≤ 28
    · refine ⟨sheet23, 89, 1, 28, by omega, by omega, entry23_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet100, 89, 29, 60, by omega, by omega, entry100_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨sheet39, 89, 1, 60, by omega, by omega, entry39_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_11_61 : schedule 2901 3200 11 61 89 36500000000000000 ⟨3512040000000000, 57685824999998765, 424840000000000⟩ 22693100000000000 7 sheet46 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry46_2901,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e7 : b ≤ 7
    · refine ⟨sheet23, 89, 1, 7, by omega, by omega, entry23_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e14 : b ≤ 14
    · refine ⟨sheet62, 89, 8, 14, by omega, by omega, entry62_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e18 : b ≤ 18
    · refine ⟨sheet39, 89, 15, 18, by omega, by omega, entry39_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e25 : b ≤ 25
    · refine ⟨sheet81, 89, 19, 25, by omega, by omega, entry81_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e37 : b ≤ 37
    · refine ⟨sheet100, 89, 26, 37, by omega, by omega, entry100_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e50 : b ≤ 50
    · refine ⟨sheet120, 89, 38, 50, by omega, by omega, entry120_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet173, 89, 51, 89, by omega, by omega, entry173_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e30 : b ≤ 30
    · refine ⟨sheet46, 89, 1, 30, by omega, by omega, entry46_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e74 : b ≤ 74
    · refine ⟨sheet100, 89, 31, 74, by omega, by omega, entry100_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet173, 89, 75, 89, by omega, by omega, entry173_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e44 : b ≤ 44
    · refine ⟨sheet46, 89, 1, 44, by omega, by omega, entry46_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet173, 89, 45, 89, by omega, by omega, entry173_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e58 : b ≤ 58
    · refine ⟨sheet46, 89, 1, 58, by omega, by omega, entry46_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet173, 89, 59, 89, by omega, by omega, entry173_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_11_90 : schedule 2901 3200 11 90 140 36500000000000000 ⟨3512040000000000, 51995964999998765, 408270000000000⟩ 26105500000000000 7 sheet84 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry84_2901,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e7 : b ≤ 7
    · refine ⟨sheet23, 89, 1, 7, by omega, by omega, entry23_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e13 : b ≤ 13
    · refine ⟨sheet62, 89, 8, 13, by omega, by omega, entry62_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e38 : b ≤ 38
    · refine ⟨sheet138, 89, 14, 38, by omega, by omega, entry138_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e45 : b ≤ 45
    · refine ⟨sheet120, 89, 39, 45, by omega, by omega, entry120_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e96 : b ≤ 96
    · refine ⟨sheet173, 89, 46, 96, by omega, by omega, entry173_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet216, 89, 97, 140, by omega, by omega, entry216_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e39 : b ≤ 39
    · refine ⟨sheet84, 89, 1, 39, by omega, by omega, entry84_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e75 : b ≤ 75
    · refine ⟨sheet138, 89, 40, 75, by omega, by omega, entry138_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet173, 89, 76, 140, by omega, by omega, entry173_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e58 : b ≤ 58
    · refine ⟨sheet84, 89, 1, 58, by omega, by omega, entry84_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet173, 89, 59, 140, by omega, by omega, entry173_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e77 : b ≤ 77
    · refine ⟨sheet84, 89, 1, 77, by omega, by omega, entry84_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet173, 89, 78, 140, by omega, by omega, entry173_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_11_141 : schedule 2901 3200 11 141 235 36500000000000000 ⟨3512040000000000, 43053214999998765, 392800000000000⟩ 26726300000000000 7 sheet98 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry98_2901,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e7 : b ≤ 7
    · refine ⟨sheet23, 89, 1, 7, by omega, by omega, entry23_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e20 : b ≤ 20
    · refine ⟨sheet106, 89, 8, 20, by omega, by omega, entry106_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e59 : b ≤ 59
    · refine ⟨sheet167, 89, 21, 59, by omega, by omega, entry167_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e160 : b ≤ 160
    · refine ⟨sheet203, 89, 60, 160, by omega, by omega, entry203_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet221, 89, 161, 235, by omega, by omega, entry221_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e43 : b ≤ 43
    · refine ⟨sheet98, 89, 1, 43, by omega, by omega, entry98_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e116 : b ≤ 116
    · refine ⟨sheet167, 89, 44, 116, by omega, by omega, entry167_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet216, 89, 117, 235, by omega, by omega, entry216_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e63 : b ≤ 63
    · refine ⟨sheet98, 89, 1, 63, by omega, by omega, entry98_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet203, 89, 64, 235, by omega, by omega, entry203_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e78 : b ≤ 78
    · refine ⟨sheet106, 89, 1, 78, by omega, by omega, entry106_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet203, 89, 79, 235, by omega, by omega, entry203_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_11_236 : schedule 2901 3200 11 236 355 36500000000000000 ⟨2942150000000000, 32307174999998765, 402590000000000⟩ 31066700000000000 6 sheet94 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry94_2901,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e5 : b ≤ 5
    · refine ⟨sheet23, 89, 1, 5, by omega, by omega, entry23_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet77, 89, 6, 6, by omega, by omega, entry77_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e10 : b ≤ 10
    · refine ⟨sheet77, 89, 7, 10, by omega, by omega, entry77_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e17 : b ≤ 17
    · refine ⟨sheet94, 89, 11, 17, by omega, by omega, entry94_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e23 : b ≤ 23
    · refine ⟨sheet138, 89, 18, 23, by omega, by omega, entry138_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e45 : b ≤ 45
    · refine ⟨sheet167, 89, 24, 45, by omega, by omega, entry167_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e59 : b ≤ 59
    · refine ⟨sheet173, 89, 46, 59, by omega, by omega, entry173_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e123 : b ≤ 123
    · refine ⟨sheet203, 89, 60, 123, by omega, by omega, entry203_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet226, 89, 124, 355, by omega, by omega, entry226_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e33 : b ≤ 33
    · refine ⟨sheet94, 89, 1, 33, by omega, by omega, entry94_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e87 : b ≤ 87
    · refine ⟨sheet167, 89, 34, 87, by omega, by omega, entry167_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e257 : b ≤ 257
    · refine ⟨sheet216, 89, 88, 257, by omega, by omega, entry216_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet226, 89, 258, 355, by omega, by omega, entry226_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e49 : b ≤ 49
    · refine ⟨sheet94, 89, 1, 49, by omega, by omega, entry94_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e128 : b ≤ 128
    · refine ⟨sheet167, 89, 50, 128, by omega, by omega, entry167_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet226, 89, 129, 355, by omega, by omega, entry226_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e65 : b ≤ 65
    · refine ⟨sheet94, 89, 1, 65, by omega, by omega, entry94_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet203, 89, 66, 355, by omega, by omega, entry203_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2901_11_356 : schedule 2901 3200 11 356 490 36500000000000000 ⟨2984800000000000, 19840349999998765, 390250000000000⟩ 31735300000000000 6 sheet118 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry118_2901,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e4 : b ≤ 4
    · refine ⟨sheet22, 89, 1, 4, by omega, by omega, entry22_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet82, 89, 5, 6, by omega, by omega, entry82_2901, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e7 : b ≤ 7
    · refine ⟨sheet82, 89, 7, 7, by omega, by omega, entry82_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet106, 89, 8, 9, by omega, by omega, entry106_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet118, 89, 10, 11, by omega, by omega, entry118_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e20 : b ≤ 20
    · refine ⟨sheet153, 89, 12, 20, by omega, by omega, entry153_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e37 : b ≤ 37
    · refine ⟨sheet177, 89, 21, 37, by omega, by omega, entry177_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e67 : b ≤ 67
    · refine ⟨sheet199, 89, 38, 67, by omega, by omega, entry199_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e129 : b ≤ 129
    · refine ⟨sheet206, 89, 68, 129, by omega, by omega, entry206_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e283 : b ≤ 283
    · refine ⟨sheet228, 89, 130, 283, by omega, by omega, entry228_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet212, 89, 284, 490, by omega, by omega, entry212_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e22 : b ≤ 22
    · refine ⟨sheet118, 89, 1, 22, by omega, by omega, entry118_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e72 : b ≤ 72
    · refine ⟨sheet177, 89, 23, 72, by omega, by omega, entry177_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e240 : b ≤ 240
    · refine ⟨sheet206, 89, 73, 240, by omega, by omega, entry206_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e484 : b ≤ 484
    · refine ⟨sheet228, 89, 241, 484, by omega, by omega, entry228_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet212, 89, 485, 490, by omega, by omega, entry212_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e33 : b ≤ 33
    · refine ⟨sheet118, 89, 1, 33, by omega, by omega, entry118_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e184 : b ≤ 184
    · refine ⟨sheet199, 89, 34, 184, by omega, by omega, entry199_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet228, 89, 185, 490, by omega, by omega, entry228_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e43 : b ≤ 43
    · refine ⟨sheet118, 89, 1, 43, by omega, by omega, entry118_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e235 : b ≤ 235
    · refine ⟨sheet199, 89, 44, 235, by omega, by omega, entry199_2901, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet228, 89, 236, 490, by omega, by omega, entry228_2901, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem projected2901_11 {u del} {M : P1.ModelAt 35193 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179011 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 151 ≤ M.overhead) (hhi : M.overhead ≤ 3429)
    (hl : 2901 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3200)
    (hp : Triad p 11 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 490)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 36500000000000000 := by
  by_cases b37 : a ≤ 37
  · exact schedule_count hlo hhi hl hh proof2901_11_1 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b60 : a ≤ 60
  · exact schedule_count hlo hhi hl hh proof2901_11_38 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b89 : a ≤ 89
  · exact schedule_count hlo hhi hl hh proof2901_11_61 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b140 : a ≤ 140
  · exact schedule_count hlo hhi hl hh proof2901_11_90 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b235 : a ≤ 235
  · exact schedule_count hlo hhi hl hh proof2901_11_141 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b355 : a ≤ 355
  · exact schedule_count hlo hhi hl hh proof2901_11_236 hp ha hp0 (by omega) (by omega) hs hz
  · exact schedule_count hlo hhi hl hh proof2901_11_356 hp ha hp0 (by omega) (by omega) hs hz

end Koala7039.Projection.Cases

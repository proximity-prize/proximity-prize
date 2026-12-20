import ProximityPrize.SubmissionLower.ScaledFund7039
import ProximityPrize.SubmissionLower.ScaledRows7039C2
import ProximityPrize.SubmissionLower.ScaledRows7039C4
import ProximityPrize.SubmissionLower.ScaledRows7039C5
import ProximityPrize.SubmissionLower.ScaledRows7039C6
import ProximityPrize.SubmissionLower.ScaledRows7039C8
import ProximityPrize.SubmissionLower.ScaledRows7039C9
import ProximityPrize.SubmissionLower.ScaledRows7039C10
import ProximityPrize.SubmissionLower.ScaledRows7039C11
import ProximityPrize.SubmissionLower.ScaledRows7039C12
import ProximityPrize.SubmissionLower.ScaledRows7039C13
import ProximityPrize.SubmissionLower.ScaledRows7039C14
import ProximityPrize.SubmissionLower.ScaledRows7039C15

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

theorem proof2601_8_1 : schedule 2601 2900 8 1 60 57190000000000000 ⟨13210494726562500, 68163101827432442, 494131054687500⟩ 59020280867325948 11 sheet40 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry40_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e6 : b ≤ 6
    · refine ⟨sheet2, 93, 1, 6, by omega, by omega, entry2_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet18, 91, 7, 11, by omega, by omega, entry18_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e19 : b ≤ 19
    · refine ⟨sheet31, 89, 12, 19, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e42 : b ≤ 42
    · refine ⟨sheet57, 89, 20, 42, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet77, 89, 43, 60, by omega, by omega, entry77_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e37 : b ≤ 37
    · refine ⟨sheet40, 89, 1, 37, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet57, 89, 38, 60, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e55 : b ≤ 55
    · refine ⟨sheet40, 89, 1, 55, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet57, 89, 56, 60, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨sheet31, 89, 1, 60, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_8_61 : schedule 2601 2900 8 61 70 57190000000000000 ⟨13210494726562500, 72377977366494942, 272295500000000⟩ 56136418656388448 11 sheet40 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry40_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e6 : b ≤ 6
    · refine ⟨sheet2, 93, 1, 6, by omega, by omega, entry2_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet18, 91, 7, 11, by omega, by omega, entry18_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e19 : b ≤ 19
    · refine ⟨sheet31, 89, 12, 19, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e40 : b ≤ 40
    · refine ⟨sheet57, 89, 20, 40, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet77, 89, 41, 70, by omega, by omega, entry77_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e37 : b ≤ 37
    · refine ⟨sheet40, 89, 1, 37, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet57, 89, 38, 70, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e55 : b ≤ 55
    · refine ⟨sheet40, 89, 1, 55, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet57, 89, 56, 70, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨sheet31, 89, 1, 70, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_8_71 : schedule 2601 2900 8 71 85 57190000000000000 ⟨13210494726562500, 71666223116494942, 309756250000000⟩ 56623408406388448 11 sheet40 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry40_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e6 : b ≤ 6
    · refine ⟨sheet2, 93, 1, 6, by omega, by omega, entry2_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet18, 91, 7, 11, by omega, by omega, entry18_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e19 : b ≤ 19
    · refine ⟨sheet31, 89, 12, 19, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e40 : b ≤ 40
    · refine ⟨sheet57, 89, 20, 40, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet91, 89, 41, 85, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e37 : b ≤ 37
    · refine ⟨sheet40, 89, 1, 37, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet91, 89, 38, 85, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e55 : b ≤ 55
    · refine ⟨sheet40, 89, 1, 55, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet57, 89, 56, 85, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e74 : b ≤ 74
    · refine ⟨sheet31, 89, 1, 74, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet57, 89, 75, 85, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_8_86 : schedule 2601 2900 8 86 100 57190000000000000 ⟨13210494726562500, 71944202616494942, 295125750000000⟩ 56433211906388448 11 sheet40 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry40_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e6 : b ≤ 6
    · refine ⟨sheet2, 93, 1, 6, by omega, by omega, entry2_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet18, 91, 7, 11, by omega, by omega, entry18_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e19 : b ≤ 19
    · refine ⟨sheet31, 89, 12, 19, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e40 : b ≤ 40
    · refine ⟨sheet57, 89, 20, 40, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e92 : b ≤ 92
    · refine ⟨sheet91, 89, 41, 92, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet108, 89, 93, 100, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e37 : b ≤ 37
    · refine ⟨sheet40, 89, 1, 37, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet91, 89, 38, 100, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e55 : b ≤ 55
    · refine ⟨sheet40, 89, 1, 55, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet57, 89, 56, 100, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e74 : b ≤ 74
    · refine ⟨sheet31, 89, 1, 74, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet57, 89, 75, 100, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_8_101 : schedule 2601 2900 8 101 130 57190000000000000 ⟨13210378822265625, 72965074966104317, 241401726562500⟩ 28630912202662616 10 sheet34 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry34_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e4 : b ≤ 4
    · refine ⟨sheet2, 93, 1, 4, by omega, by omega, entry2_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e10 : b ≤ 10
    · refine ⟨sheet21, 90, 5, 10, by omega, by omega, entry21_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e19 : b ≤ 19
    · refine ⟨sheet31, 89, 11, 19, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e39 : b ≤ 39
    · refine ⟨sheet57, 89, 20, 39, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e88 : b ≤ 88
    · refine ⟨sheet91, 89, 40, 88, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet108, 89, 89, 130, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e37 : b ≤ 37
    · refine ⟨sheet40, 89, 1, 37, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet91, 89, 38, 130, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e55 : b ≤ 55
    · refine ⟨sheet40, 89, 1, 55, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet77, 89, 56, 130, by omega, by omega, entry77_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e74 : b ≤ 74
    · refine ⟨sheet31, 89, 1, 74, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet57, 89, 75, 130, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_8_131 : schedule 2601 2900 8 131 190 57190000000000000 ⟨8174022779296875, 73679561052041817, 468868566406250⟩ 5516964319979314 5 sheet38 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry38_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e4 : b ≤ 4
    · refine ⟨sheet10, 92, 1, 4, by omega, by omega, entry10_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e5 : b ≤ 5
    · refine ⟨sheet21, 90, 5, 5, by omega, by omega, entry21_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e8 : b ≤ 8
    · refine ⟨sheet21, 90, 6, 8, by omega, by omega, entry21_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e18 : b ≤ 18
    · refine ⟨sheet38, 89, 9, 18, by omega, by omega, entry38_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e19 : b ≤ 19
    · refine ⟨sheet31, 89, 19, 19, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e42 : b ≤ 42
    · refine ⟨sheet57, 89, 20, 42, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e109 : b ≤ 109
    · refine ⟨sheet91, 89, 43, 109, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet108, 89, 110, 190, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e37 : b ≤ 37
    · refine ⟨sheet38, 89, 1, 37, by omega, by omega, entry38_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet91, 89, 38, 190, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e55 : b ≤ 55
    · refine ⟨sheet38, 89, 1, 55, by omega, by omega, entry38_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet77, 89, 56, 190, by omega, by omega, entry77_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e74 : b ≤ 74
    · refine ⟨sheet31, 89, 1, 74, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet77, 89, 75, 190, by omega, by omega, entry77_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_8_191 : schedule 2601 2900 8 191 300 57190000000000000 ⟨7136306320312500, 66940547714843899, 309118236328125⟩ 28460725862255357 8 sheet62 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry62_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e4 : b ≤ 4
    · refine ⟨sheet10, 92, 1, 4, by omega, by omega, entry10_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e8 : b ≤ 8
    · refine ⟨sheet21, 90, 5, 8, by omega, by omega, entry21_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e33 : b ≤ 33
    · refine ⟨sheet62, 89, 9, 33, by omega, by omega, entry62_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e35 : b ≤ 35
    · refine ⟨sheet57, 89, 34, 35, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e81 : b ≤ 81
    · refine ⟨sheet91, 89, 36, 81, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e124 : b ≤ 124
    · refine ⟨sheet108, 89, 82, 124, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet114, 89, 125, 300, by omega, by omega, entry114_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e67 : b ≤ 67
    · refine ⟨sheet62, 89, 1, 67, by omega, by omega, entry62_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e242 : b ≤ 242
    · refine ⟨sheet108, 89, 68, 242, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet114, 89, 243, 300, by omega, by omega, entry114_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e99 : b ≤ 99
    · refine ⟨sheet62, 89, 1, 99, by omega, by omega, entry62_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet108, 89, 100, 300, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e131 : b ≤ 131
    · refine ⟨sheet62, 89, 1, 131, by omega, by omega, entry62_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet91, 89, 132, 300, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_8_301 : schedule 2601 2900 8 301 398 57190000000000000 ⟨3007818082031250, 42053590698979166, 440033208984375⟩ 33025363933879304 9 sheet68 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry68_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e5 : b ≤ 5
    · refine ⟨sheet20, 90, 1, 5, by omega, by omega, entry20_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e8 : b ≤ 8
    · refine ⟨sheet21, 90, 6, 8, by omega, by omega, entry21_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet38, 89, 9, 9, by omega, by omega, entry38_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e20 : b ≤ 20
    · refine ⟨sheet62, 89, 10, 20, by omega, by omega, entry62_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e35 : b ≤ 35
    · refine ⟨sheet68, 89, 21, 35, by omega, by omega, entry68_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e57 : b ≤ 57
    · refine ⟨sheet91, 89, 36, 57, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e96 : b ≤ 96
    · refine ⟨sheet108, 89, 58, 96, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet114, 89, 97, 398, by omega, by omega, entry114_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e69 : b ≤ 69
    · refine ⟨sheet68, 89, 1, 69, by omega, by omega, entry68_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e185 : b ≤ 185
    · refine ⟨sheet108, 89, 70, 185, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet114, 89, 186, 398, by omega, by omega, entry114_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e102 : b ≤ 102
    · refine ⟨sheet68, 89, 1, 102, by omega, by omega, entry68_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet114, 89, 103, 398, by omega, by omega, entry114_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e133 : b ≤ 133
    · refine ⟨sheet68, 89, 1, 133, by omega, by omega, entry68_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet114, 89, 134, 398, by omega, by omega, entry114_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem projected2601_8 {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179050 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3322)
    (hl : 2601 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2900)
    (hp : Triad p 8 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 57190000000000000 := by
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




theorem proof2601_9_1 : schedule 2601 2900 9 1 60 62680000000000000 ⟨13352404337882993, 70574430827093030, 691686966590877⟩ 66509157390324033 11 sheet40 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry40_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e6 : b ≤ 6
    · refine ⟨sheet2, 94, 1, 6, by omega, by omega, entry2_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet18, 91, 7, 11, by omega, by omega, entry18_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e19 : b ≤ 19
    · refine ⟨sheet31, 89, 12, 19, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e44 : b ≤ 44
    · refine ⟨sheet57, 89, 20, 44, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet77, 89, 45, 60, by omega, by omega, entry77_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e37 : b ≤ 37
    · refine ⟨sheet40, 89, 1, 37, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet57, 89, 38, 60, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e55 : b ≤ 55
    · refine ⟨sheet40, 89, 1, 55, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet57, 89, 56, 60, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨sheet31, 89, 1, 60, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_9_61 : schedule 2601 2900 9 61 70 62680000000000000 ⟨13352404337882993, 78142317757202496, 293377128164063⟩ 61331129490775451 11 sheet40 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry40_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e6 : b ≤ 6
    · refine ⟨sheet2, 94, 1, 6, by omega, by omega, entry2_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet18, 91, 7, 11, by omega, by omega, entry18_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e19 : b ≤ 19
    · refine ⟨sheet31, 89, 12, 19, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e40 : b ≤ 40
    · refine ⟨sheet57, 89, 20, 40, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet77, 89, 41, 70, by omega, by omega, entry77_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e37 : b ≤ 37
    · refine ⟨sheet40, 89, 1, 37, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet57, 89, 38, 70, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e55 : b ≤ 55
    · refine ⟨sheet40, 89, 1, 55, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet57, 89, 56, 70, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨sheet31, 89, 1, 70, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_9_71 : schedule 2601 2900 9 71 85 62680000000000000 ⟨13352404337882993, 79473730056333353, 223302796630860⟩ 60420163180843812 11 sheet40 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry40_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e6 : b ≤ 6
    · refine ⟨sheet2, 94, 1, 6, by omega, by omega, entry2_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet18, 91, 7, 11, by omega, by omega, entry18_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e19 : b ≤ 19
    · refine ⟨sheet31, 89, 12, 19, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e39 : b ≤ 39
    · refine ⟨sheet57, 89, 20, 39, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet91, 89, 40, 85, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e37 : b ≤ 37
    · refine ⟨sheet40, 89, 1, 37, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet91, 89, 38, 85, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e55 : b ≤ 55
    · refine ⟨sheet40, 89, 1, 55, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet57, 89, 56, 85, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e74 : b ≤ 74
    · refine ⟨sheet31, 89, 1, 74, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet57, 89, 75, 85, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_9_86 : schedule 2601 2900 9 86 100 62680000000000000 ⟨13352404337882993, 79929305062143831, 199325164746098⟩ 60108453966341906 11 sheet40 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry40_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e6 : b ≤ 6
    · refine ⟨sheet2, 94, 1, 6, by omega, by omega, entry2_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet18, 91, 7, 11, by omega, by omega, entry18_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e19 : b ≤ 19
    · refine ⟨sheet31, 89, 12, 19, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e39 : b ≤ 39
    · refine ⟨sheet57, 89, 20, 39, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e83 : b ≤ 83
    · refine ⟨sheet91, 89, 40, 83, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet108, 89, 84, 100, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e37 : b ≤ 37
    · refine ⟨sheet40, 89, 1, 37, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet91, 89, 38, 100, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e55 : b ≤ 55
    · refine ⟨sheet40, 89, 1, 55, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet57, 89, 56, 100, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e74 : b ≤ 74
    · refine ⟨sheet31, 89, 1, 74, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet57, 89, 75, 100, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_9_101 : schedule 2601 2900 9 101 130 62680000000000000 ⟨13352287188520428, 78560759239319244, 271360058019106⟩ 31766260458661222 10 sheet34 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry34_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e4 : b ≤ 4
    · refine ⟨sheet2, 94, 1, 4, by omega, by omega, entry2_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e10 : b ≤ 10
    · refine ⟨sheet21, 91, 5, 10, by omega, by omega, entry21_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e19 : b ≤ 19
    · refine ⟨sheet31, 89, 11, 19, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e39 : b ≤ 39
    · refine ⟨sheet57, 89, 20, 39, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e88 : b ≤ 88
    · refine ⟨sheet91, 89, 40, 88, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet108, 89, 89, 130, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e37 : b ≤ 37
    · refine ⟨sheet40, 89, 1, 37, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet91, 89, 38, 130, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e55 : b ≤ 55
    · refine ⟨sheet40, 89, 1, 55, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet77, 89, 56, 130, by omega, by omega, entry77_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e74 : b ≤ 74
    · refine ⟨sheet31, 89, 1, 74, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet57, 89, 75, 130, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_9_131 : schedule 2601 2900 9 131 190 62680000000000000 ⟨8360811971714399, 78942825382732349, 513960535566102⟩ 6146573375754646 5 sheet38 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry38_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e4 : b ≤ 4
    · refine ⟨sheet10, 93, 1, 4, by omega, by omega, entry10_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e5 : b ≤ 5
    · refine ⟨sheet21, 91, 5, 5, by omega, by omega, entry21_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e8 : b ≤ 8
    · refine ⟨sheet21, 91, 6, 8, by omega, by omega, entry21_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e18 : b ≤ 18
    · refine ⟨sheet38, 89, 9, 18, by omega, by omega, entry38_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e19 : b ≤ 19
    · refine ⟨sheet31, 89, 19, 19, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e42 : b ≤ 42
    · refine ⟨sheet57, 89, 20, 42, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e109 : b ≤ 109
    · refine ⟨sheet91, 89, 43, 109, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet108, 89, 110, 190, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e37 : b ≤ 37
    · refine ⟨sheet40, 89, 1, 37, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet91, 89, 38, 190, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e55 : b ≤ 55
    · refine ⟨sheet40, 89, 1, 55, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet77, 89, 56, 190, by omega, by omega, entry77_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e74 : b ≤ 74
    · refine ⟨sheet31, 89, 1, 74, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet77, 89, 75, 190, by omega, by omega, entry77_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_9_191 : schedule 2601 2900 9 191 300 62680000000000000 ⟨8282017999081420, 70885011007966770, 334077118925402⟩ 16263418951843668 8 sheet62 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry62_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e4 : b ≤ 4
    · refine ⟨sheet10, 93, 1, 4, by omega, by omega, entry10_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e8 : b ≤ 8
    · refine ⟨sheet21, 91, 5, 8, by omega, by omega, entry21_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e33 : b ≤ 33
    · refine ⟨sheet62, 89, 9, 33, by omega, by omega, entry62_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e35 : b ≤ 35
    · refine ⟨sheet57, 89, 34, 35, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e80 : b ≤ 80
    · refine ⟨sheet91, 89, 36, 80, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e122 : b ≤ 122
    · refine ⟨sheet108, 89, 81, 122, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet114, 89, 123, 300, by omega, by omega, entry114_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e66 : b ≤ 66
    · refine ⟨sheet62, 89, 1, 66, by omega, by omega, entry62_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e239 : b ≤ 239
    · refine ⟨sheet108, 89, 67, 239, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet114, 89, 240, 300, by omega, by omega, entry114_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e98 : b ≤ 98
    · refine ⟨sheet62, 89, 1, 98, by omega, by omega, entry62_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet108, 89, 99, 300, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e130 : b ≤ 130
    · refine ⟨sheet62, 89, 1, 130, by omega, by omega, entry62_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet91, 89, 131, 300, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_9_301 : schedule 2601 2900 9 301 398 62680000000000000 ⟨2972570213882444, 46242282709117515, 471265253543932⟩ 36780043712793594 9 sheet68 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry68_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e5 : b ≤ 5
    · refine ⟨sheet20, 91, 1, 5, by omega, by omega, entry20_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e8 : b ≤ 8
    · refine ⟨sheet21, 91, 6, 8, by omega, by omega, entry21_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet38, 89, 9, 9, by omega, by omega, entry38_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e21 : b ≤ 21
    · refine ⟨sheet62, 89, 10, 21, by omega, by omega, entry62_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e36 : b ≤ 36
    · refine ⟨sheet68, 89, 22, 36, by omega, by omega, entry68_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e57 : b ≤ 57
    · refine ⟨sheet91, 89, 37, 57, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e96 : b ≤ 96
    · refine ⟨sheet108, 89, 58, 96, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet114, 89, 97, 398, by omega, by omega, entry114_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e71 : b ≤ 71
    · refine ⟨sheet68, 89, 1, 71, by omega, by omega, entry68_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e185 : b ≤ 185
    · refine ⟨sheet108, 89, 72, 185, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet114, 89, 186, 398, by omega, by omega, entry114_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e104 : b ≤ 104
    · refine ⟨sheet68, 89, 1, 104, by omega, by omega, entry68_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet114, 89, 105, 398, by omega, by omega, entry114_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e137 : b ≤ 137
    · refine ⟨sheet68, 89, 1, 137, by omega, by omega, entry68_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet114, 89, 138, 398, by omega, by omega, entry114_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem projected2601_9 {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179050 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3322)
    (hl : 2601 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2900)
    (hp : Triad p 9 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 62680000000000000 := by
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

end Koala7039.Projection.Cases

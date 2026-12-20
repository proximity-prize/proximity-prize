import ProximityPrize.SubmissionLower.ScaledFund7039
import ProximityPrize.SubmissionLower.ScaledRows7039C1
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
import ProximityPrize.SubmissionLower.ScaledRows7039C12
import ProximityPrize.SubmissionLower.ScaledRows7039C13
import ProximityPrize.SubmissionLower.ScaledRows7039C14
import ProximityPrize.SubmissionLower.ScaledRows7039C15
import ProximityPrize.SubmissionLower.ScaledRows7039C17
import ProximityPrize.SubmissionLower.ScaledRows7039C18
import ProximityPrize.SubmissionLower.ScaledRows7039C19
import ProximityPrize.SubmissionLower.ScaledRows7039C20
import ProximityPrize.SubmissionLower.ScaledRows7039C21
import ProximityPrize.SubmissionLower.ScaledRows7039C22
import ProximityPrize.SubmissionLower.ScaledRows7039C23
import ProximityPrize.SubmissionLower.ScaledRows7039C24
import ProximityPrize.SubmissionLower.ScaledRows7039C27
import ProximityPrize.SubmissionLower.ScaledRows7039C28

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

theorem proof2601_9_1 : schedule 2601 2750 9 1 37 35100000000000000 ⟨4078970000000000, 70301434999998765, 12210000000000⟩ 0 1 sheet2 90 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry2_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e1 : b ≤ 1
    · refine ⟨sheet2, 90, 1, 1, by omega, by omega, entry2_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet15, 89, 2, 9, by omega, by omega, entry15_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet18, 89, 10, 11, by omega, by omega, entry18_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e15 : b ≤ 15
    · refine ⟨sheet27, 89, 12, 15, by omega, by omega, entry27_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e20 : b ≤ 20
    · refine ⟨sheet34, 89, 16, 20, by omega, by omega, entry34_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e25 : b ≤ 25
    · refine ⟨sheet68, 89, 21, 25, by omega, by omega, entry68_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e33 : b ≤ 33
    · refine ⟨sheet85, 89, 26, 33, by omega, by omega, entry85_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet89, 89, 34, 37, by omega, by omega, entry89_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e17 : b ≤ 17
    · refine ⟨sheet15, 89, 1, 17, by omega, by omega, entry15_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet34, 89, 18, 37, by omega, by omega, entry34_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e26 : b ≤ 26
    · refine ⟨sheet15, 89, 1, 26, by omega, by omega, entry15_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet85, 89, 27, 37, by omega, by omega, entry85_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨sheet18, 89, 1, 37, by omega, by omega, entry18_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_9_38 : schedule 2601 2750 9 38 60 35100000000000000 ⟨4094500000000000, 66223224999998765, 275010000000000⟩ 0 1 sheet2 90 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry2_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e1 : b ≤ 1
    · refine ⟨sheet15, 89, 1, 1, by omega, by omega, entry15_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e8 : b ≤ 8
    · refine ⟨sheet15, 89, 2, 8, by omega, by omega, entry15_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet8, 89, 9, 9, by omega, by omega, entry8_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet18, 89, 10, 11, by omega, by omega, entry18_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e15 : b ≤ 15
    · refine ⟨sheet27, 89, 12, 15, by omega, by omega, entry27_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e20 : b ≤ 20
    · refine ⟨sheet34, 89, 16, 20, by omega, by omega, entry34_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e26 : b ≤ 26
    · refine ⟨sheet68, 89, 21, 26, by omega, by omega, entry68_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e35 : b ≤ 35
    · refine ⟨sheet85, 89, 27, 35, by omega, by omega, entry85_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e46 : b ≤ 46
    · refine ⟨sheet101, 89, 36, 46, by omega, by omega, entry101_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e52 : b ≤ 52
    · refine ⟨sheet116, 89, 47, 52, by omega, by omega, entry116_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e58 : b ≤ 58
    · refine ⟨sheet115, 89, 53, 58, by omega, by omega, entry115_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet131, 89, 59, 60, by omega, by omega, entry131_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e17 : b ≤ 17
    · refine ⟨sheet15, 89, 1, 17, by omega, by omega, entry15_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e40 : b ≤ 40
    · refine ⟨sheet34, 89, 18, 40, by omega, by omega, entry34_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet101, 89, 41, 60, by omega, by omega, entry101_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e25 : b ≤ 25
    · refine ⟨sheet15, 89, 1, 25, by omega, by omega, entry15_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet85, 89, 26, 60, by omega, by omega, entry85_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e45 : b ≤ 45
    · refine ⟨sheet18, 89, 1, 45, by omega, by omega, entry18_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet116, 89, 46, 60, by omega, by omega, entry116_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_9_61 : schedule 2601 2750 9 61 89 35100000000000000 ⟨3336810000000000, 56559477499998765, 413380000000000⟩ 31245500000000000 8 sheet38 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry38_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e8 : b ≤ 8
    · refine ⟨sheet15, 89, 1, 8, by omega, by omega, entry15_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e18 : b ≤ 18
    · refine ⟨sheet61, 89, 9, 18, by omega, by omega, entry61_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e35 : b ≤ 35
    · refine ⟨sheet108, 89, 19, 35, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e43 : b ≤ 43
    · refine ⟨sheet101, 89, 36, 43, by omega, by omega, entry101_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e49 : b ≤ 49
    · refine ⟨sheet116, 89, 44, 49, by omega, by omega, entry116_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e56 : b ≤ 56
    · refine ⟨sheet115, 89, 50, 56, by omega, by omega, entry115_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet161, 89, 57, 89, by omega, by omega, entry161_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e28 : b ≤ 28
    · refine ⟨sheet38, 89, 1, 28, by omega, by omega, entry38_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e69 : b ≤ 69
    · refine ⟨sheet108, 89, 29, 69, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet161, 89, 70, 89, by omega, by omega, entry161_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e41 : b ≤ 41
    · refine ⟨sheet38, 89, 1, 41, by omega, by omega, entry38_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet108, 89, 42, 89, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e54 : b ≤ 54
    · refine ⟨sheet38, 89, 1, 54, by omega, by omega, entry38_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet161, 89, 55, 89, by omega, by omega, entry161_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_9_90 : schedule 2601 2750 9 90 140 35100000000000000 ⟨4101850000000000, 46339937499998765, 470270000000000⟩ 30071000000000000 7 sheet49 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry49_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e7 : b ≤ 7
    · refine ⟨sheet15, 89, 1, 7, by omega, by omega, entry15_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e17 : b ≤ 17
    · refine ⟨sheet69, 89, 8, 17, by omega, by omega, entry69_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e30 : b ≤ 30
    · refine ⟨sheet108, 89, 18, 30, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e73 : b ≤ 73
    · refine ⟨sheet154, 89, 31, 73, by omega, by omega, entry154_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet178, 89, 74, 140, by omega, by omega, entry178_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e30 : b ≤ 30
    · refine ⟨sheet49, 89, 1, 30, by omega, by omega, entry49_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet154, 89, 31, 140, by omega, by omega, entry154_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e45 : b ≤ 45
    · refine ⟨sheet49, 89, 1, 45, by omega, by omega, entry49_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet154, 89, 46, 140, by omega, by omega, entry154_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e59 : b ≤ 59
    · refine ⟨sheet49, 89, 1, 59, by omega, by omega, entry49_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet161, 89, 60, 140, by omega, by omega, entry161_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_9_141 : schedule 2601 2750 9 141 235 35100000000000000 ⟨3950580000000000, 36819372499998765, 460870000000000⟩ 28258200000000000 6 sheet73 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry73_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e6 : b ≤ 6
    · refine ⟨sheet15, 89, 1, 6, by omega, by omega, entry15_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e14 : b ≤ 14
    · refine ⟨sheet76, 89, 7, 14, by omega, by omega, entry76_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e32 : b ≤ 32
    · refine ⟨sheet124, 89, 15, 32, by omega, by omega, entry124_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e58 : b ≤ 58
    · refine ⟨sheet154, 89, 33, 58, by omega, by omega, entry154_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e129 : b ≤ 129
    · refine ⟨sheet187, 89, 59, 129, by omega, by omega, entry187_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet211, 89, 130, 235, by omega, by omega, entry211_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e30 : b ≤ 30
    · refine ⟨sheet73, 89, 1, 30, by omega, by omega, entry73_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e113 : b ≤ 113
    · refine ⟨sheet154, 89, 31, 113, by omega, by omega, entry154_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet211, 89, 114, 235, by omega, by omega, entry211_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e45 : b ≤ 45
    · refine ⟨sheet73, 89, 1, 45, by omega, by omega, entry73_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e165 : b ≤ 165
    · refine ⟨sheet154, 89, 46, 165, by omega, by omega, entry154_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet211, 89, 166, 235, by omega, by omega, entry211_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e56 : b ≤ 56
    · refine ⟨sheet76, 89, 1, 56, by omega, by omega, entry76_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet187, 89, 57, 235, by omega, by omega, entry187_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_9_236 : schedule 2601 2750 9 236 355 35100000000000000 ⟨3531140000000000, 27904367499998765, 430990000000000⟩ 26351700000000000 6 sheet92 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry92_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e5 : b ≤ 5
    · refine ⟨sheet15, 89, 1, 5, by omega, by omega, entry15_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet60, 89, 6, 6, by omega, by omega, entry60_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e10 : b ≤ 10
    · refine ⟨sheet76, 89, 7, 10, by omega, by omega, entry76_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet73, 89, 11, 11, by omega, by omega, entry73_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e14 : b ≤ 14
    · refine ⟨sheet92, 89, 12, 14, by omega, by omega, entry92_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e24 : b ≤ 24
    · refine ⟨sheet124, 89, 15, 24, by omega, by omega, entry124_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e54 : b ≤ 54
    · refine ⟨sheet170, 89, 25, 54, by omega, by omega, entry170_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e88 : b ≤ 88
    · refine ⟨sheet187, 89, 55, 88, by omega, by omega, entry187_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e211 : b ≤ 211
    · refine ⟨sheet210, 89, 89, 211, by omega, by omega, entry210_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet205, 89, 212, 355, by omega, by omega, entry205_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e29 : b ≤ 29
    · refine ⟨sheet92, 89, 1, 29, by omega, by omega, entry92_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e104 : b ≤ 104
    · refine ⟨sheet170, 89, 30, 104, by omega, by omega, entry170_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet210, 89, 105, 355, by omega, by omega, entry210_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e43 : b ≤ 43
    · refine ⟨sheet92, 89, 1, 43, by omega, by omega, entry92_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e152 : b ≤ 152
    · refine ⟨sheet170, 89, 44, 152, by omega, by omega, entry170_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet210, 89, 153, 355, by omega, by omega, entry210_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e56 : b ≤ 56
    · refine ⟨sheet92, 89, 1, 56, by omega, by omega, entry92_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e313 : b ≤ 313
    · refine ⟨sheet187, 89, 57, 313, by omega, by omega, entry187_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet205, 89, 314, 355, by omega, by omega, entry205_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_9_356 : schedule 2601 2750 9 356 490 35100000000000000 ⟨3605360000000000, 13732444999998765, 424810000000000⟩ 26622200000000000 6 sheet96 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry96_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e3 : b ≤ 3
    · refine ⟨sheet14, 89, 1, 3, by omega, by omega, entry14_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e4 : b ≤ 4
    · refine ⟨sheet11, 90, 4, 4, by omega, by omega, entry11_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet59, 89, 5, 6, by omega, by omega, entry59_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e8 : b ≤ 8
    · refine ⟨sheet102, 89, 7, 8, by omega, by omega, entry102_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet111, 89, 9, 9, by omega, by omega, entry111_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e12 : b ≤ 12
    · refine ⟨sheet134, 89, 10, 12, by omega, by omega, entry134_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e17 : b ≤ 17
    · refine ⟨sheet142, 89, 13, 17, by omega, by omega, entry142_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e21 : b ≤ 21
    · refine ⟨sheet147, 89, 18, 21, by omega, by omega, entry147_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e27 : b ≤ 27
    · refine ⟨sheet168, 89, 22, 27, by omega, by omega, entry168_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e33 : b ≤ 33
    · refine ⟨sheet163, 89, 28, 33, by omega, by omega, entry163_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e45 : b ≤ 45
    · refine ⟨sheet183, 89, 34, 45, by omega, by omega, entry183_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e53 : b ≤ 53
    · refine ⟨sheet201, 89, 46, 53, by omega, by omega, entry201_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e61 : b ≤ 61
    · refine ⟨sheet186, 89, 54, 61, by omega, by omega, entry186_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e74 : b ≤ 74
    · refine ⟨sheet189, 89, 62, 74, by omega, by omega, entry189_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e81 : b ≤ 81
    · refine ⟨sheet198, 89, 75, 81, by omega, by omega, entry198_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e107 : b ≤ 107
    · refine ⟨sheet209, 89, 82, 107, by omega, by omega, entry209_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e137 : b ≤ 137
    · refine ⟨sheet215, 89, 108, 137, by omega, by omega, entry215_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e176 : b ≤ 176
    · refine ⟨sheet195, 89, 138, 176, by omega, by omega, entry195_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e350 : b ≤ 350
    · refine ⟨sheet204, 89, 177, 350, by omega, by omega, entry204_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet218, 89, 351, 490, by omega, by omega, entry218_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e14 : b ≤ 14
    · refine ⟨sheet96, 89, 1, 14, by omega, by omega, entry96_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e33 : b ≤ 33
    · refine ⟨sheet142, 89, 15, 33, by omega, by omega, entry142_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e87 : b ≤ 87
    · refine ⟨sheet183, 89, 34, 87, by omega, by omega, entry183_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e198 : b ≤ 198
    · refine ⟨sheet209, 89, 88, 198, by omega, by omega, entry209_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet204, 89, 199, 490, by omega, by omega, entry204_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e20 : b ≤ 20
    · refine ⟨sheet96, 89, 1, 20, by omega, by omega, entry96_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e76 : b ≤ 76
    · refine ⟨sheet168, 89, 21, 76, by omega, by omega, entry168_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e216 : b ≤ 216
    · refine ⟨sheet198, 89, 77, 216, by omega, by omega, entry198_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet204, 89, 217, 490, by omega, by omega, entry204_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e31 : b ≤ 31
    · refine ⟨sheet102, 89, 1, 31, by omega, by omega, entry102_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e123 : b ≤ 123
    · refine ⟨sheet163, 89, 32, 123, by omega, by omega, entry163_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet195, 89, 124, 490, by omega, by omega, entry195_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem projected2601_9 {u del} {M : P1.ModelAt 35193 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179011 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 151 ≤ M.overhead) (hhi : M.overhead ≤ 3429)
    (hl : 2601 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2750)
    (hp : Triad p 9 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 490)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 35100000000000000 := by
  by_cases b37 : a ≤ 37
  · exact schedule_count hlo hhi hl hh proof2601_9_1 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b60 : a ≤ 60
  · exact schedule_count hlo hhi hl hh proof2601_9_38 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b89 : a ≤ 89
  · exact schedule_count hlo hhi hl hh proof2601_9_61 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b140 : a ≤ 140
  · exact schedule_count hlo hhi hl hh proof2601_9_90 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b235 : a ≤ 235
  · exact schedule_count hlo hhi hl hh proof2601_9_141 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b355 : a ≤ 355
  · exact schedule_count hlo hhi hl hh proof2601_9_236 hp ha hp0 (by omega) (by omega) hs hz
  · exact schedule_count hlo hhi hl hh proof2601_9_356 hp ha hp0 (by omega) (by omega) hs hz

end Koala7039.Projection.Cases

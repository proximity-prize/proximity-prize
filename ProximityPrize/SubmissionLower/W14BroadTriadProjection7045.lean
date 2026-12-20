import ProximityPrize.SubmissionLower.W14BroadProjectionDevices7045
import ProximityPrize.SubmissionLower.ScaledFund7039

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem w141triad1 : schedule 2031 2340 9 1 37 54857095628477018 ⟨8135710493416604,47278975535006474,5976972317747489⟩ 0 1 w141dev016 92 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w141dev016_broad_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w141dev012, 90, 1, 1, by omega, by omega, w141dev012_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    refine ⟨w141dev013, 89, 2, 37, by omega, by omega, w141dev013_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w141dev013, 89, 1, 37, by omega, by omega, w141dev013_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w141dev014, 89, 1, 37, by omega, by omega, w141dev014_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w141dev015, 89, 1, 37, by omega, by omega, w141dev015_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w141triad38 : schedule 2031 2340 9 38 60 54857095628477018 ⟨5734033470727991,105737116724450791,469065339743104⟩ 0 1 w141dev016 92 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w141dev016_broad_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w141dev012, 90, 1, 1, by omega, by omega, w141dev012_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop11 : b ≤ 11
    · refine ⟨w141dev012, 90, 2, 11, by omega, by omega, w141dev012_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop17 : b ≤ 17
    · refine ⟨w141dev017, 89, 12, 17, by omega, by omega, w141dev017_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop25 : b ≤ 25
    · refine ⟨w141dev018, 89, 18, 25, by omega, by omega, w141dev018_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop36 : b ≤ 36
    · refine ⟨w141dev019, 89, 26, 36, by omega, by omega, w141dev019_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop46 : b ≤ 46
    · refine ⟨w141dev020, 89, 37, 46, by omega, by omega, w141dev020_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop56 : b ≤ 56
    · refine ⟨w141dev021, 89, 47, 56, by omega, by omega, w141dev021_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w141dev022, 89, 57, 60, by omega, by omega, w141dev022_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop22 : b ≤ 22
    · refine ⟨w141dev023, 90, 1, 22, by omega, by omega, w141dev023_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w141dev024, 89, 23, 60, by omega, by omega, w141dev024_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w141dev025, 89, 1, 60, by omega, by omega, w141dev025_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w141dev015, 89, 1, 60, by omega, by omega, w141dev015_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w141triad61 : schedule 2031 2340 9 61 89 54857095628477018 ⟨5734033470727991,105270408117562935,337199492271210⟩ 0 1 w141dev016 92 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w141dev016_broad_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w141dev012, 90, 1, 1, by omega, by omega, w141dev012_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop11 : b ≤ 11
    · refine ⟨w141dev012, 90, 2, 11, by omega, by omega, w141dev012_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop17 : b ≤ 17
    · refine ⟨w141dev017, 89, 12, 17, by omega, by omega, w141dev017_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop40 : b ≤ 40
    · refine ⟨w141dev026, 89, 18, 40, by omega, by omega, w141dev026_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop64 : b ≤ 64
    · refine ⟨w141dev027, 89, 41, 64, by omega, by omega, w141dev027_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop86 : b ≤ 86
    · refine ⟨w141dev028, 89, 65, 86, by omega, by omega, w141dev028_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w141dev029, 89, 87, 89, by omega, by omega, w141dev029_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop21 : b ≤ 21
    · refine ⟨w141dev023, 90, 1, 21, by omega, by omega, w141dev023_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop80 : b ≤ 80
    · refine ⟨w141dev030, 89, 22, 80, by omega, by omega, w141dev030_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w141dev028, 89, 81, 89, by omega, by omega, w141dev028_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w141dev031, 89, 1, 89, by omega, by omega, w141dev031_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w141dev032, 89, 1, 89, by omega, by omega, w141dev032_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w141triad90 : schedule 2031 2340 9 90 140 54857095628477018 ⟨5827322901939377,97230834853994145,432736625255852⟩ 0 1 w141dev037 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w141dev037_broad_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w141dev012, 90, 1, 1, by omega, by omega, w141dev012_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop10 : b ≤ 10
    · refine ⟨w141dev012, 90, 2, 10, by omega, by omega, w141dev012_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop34 : b ≤ 34
    · refine ⟨w141dev033, 89, 11, 34, by omega, by omega, w141dev033_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop79 : b ≤ 79
    · refine ⟨w141dev034, 89, 35, 79, by omega, by omega, w141dev034_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop120 : b ≤ 120
    · refine ⟨w141dev035, 89, 80, 120, by omega, by omega, w141dev035_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w141dev036, 89, 121, 140, by omega, by omega, w141dev036_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop40 : b ≤ 40
    · refine ⟨w141dev037, 89, 1, 40, by omega, by omega, w141dev037_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w141dev038, 89, 41, 140, by omega, by omega, w141dev038_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop101 : b ≤ 101
    · refine ⟨w141dev039, 89, 1, 101, by omega, by omega, w141dev039_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w141dev035, 89, 102, 140, by omega, by omega, w141dev035_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w141dev040, 89, 1, 140, by omega, by omega, w141dev040_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w141triad141 : schedule 2031 2340 9 141 235 54857095628477018 ⟨5734033470727990,37894449368854819,1086519940455409⟩ 44182403799948928 8 w141dev045 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w141dev045_broad_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop8 : b ≤ 8
    · refine ⟨w141dev012, 90, 1, 8, by omega, by omega, w141dev012_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop17 : b ≤ 17
    · refine ⟨w141dev041, 89, 9, 17, by omega, by omega, w141dev041_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop37 : b ≤ 37
    · refine ⟨w141dev042, 89, 18, 37, by omega, by omega, w141dev042_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop124 : b ≤ 124
    · refine ⟨w141dev043, 89, 38, 124, by omega, by omega, w141dev043_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w141dev044, 89, 125, 235, by omega, by omega, w141dev044_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop25 : b ≤ 25
    · refine ⟨w141dev045, 89, 1, 25, by omega, by omega, w141dev045_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop72 : b ≤ 72
    · refine ⟨w141dev042, 89, 26, 72, by omega, by omega, w141dev042_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w141dev046, 89, 73, 235, by omega, by omega, w141dev046_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop73 : b ≤ 73
    · refine ⟨w141dev047, 89, 1, 73, by omega, by omega, w141dev047_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w141dev035, 89, 74, 235, by omega, by omega, w141dev035_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop179 : b ≤ 179
    · refine ⟨w141dev048, 89, 1, 179, by omega, by omega, w141dev048_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w141dev044, 89, 180, 235, by omega, by omega, w141dev044_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w141triad236 : schedule 2031 2340 9 236 355 54857095628477018 ⟨5734033470727990,51532879724636290,680388061854100⟩ 0 1 w141dev054 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w141dev054_broad_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w141dev012, 90, 1, 1, by omega, by omega, w141dev012_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop4 : b ≤ 4
    · refine ⟨w141dev012, 90, 2, 4, by omega, by omega, w141dev012_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop7 : b ≤ 7
    · refine ⟨w141dev049, 90, 5, 7, by omega, by omega, w141dev049_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop20 : b ≤ 20
    · refine ⟨w141dev050, 89, 8, 20, by omega, by omega, w141dev050_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop54 : b ≤ 54
    · refine ⟨w141dev051, 89, 21, 54, by omega, by omega, w141dev051_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop135 : b ≤ 135
    · refine ⟨w141dev052, 89, 55, 135, by omega, by omega, w141dev052_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop175 : b ≤ 175
    · refine ⟨w141dev010, 89, 136, 175, by omega, by omega, w141dev010_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w141dev053, 89, 176, 355, by omega, by omega, w141dev053_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop35 : b ≤ 35
    · refine ⟨w141dev054, 89, 1, 35, by omega, by omega, w141dev054_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop127 : b ≤ 127
    · refine ⟨w141dev055, 89, 36, 127, by omega, by omega, w141dev055_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop332 : b ≤ 332
    · refine ⟨w141dev010, 89, 128, 332, by omega, by omega, w141dev010_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w141dev053, 89, 333, 355, by omega, by omega, w141dev053_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop106 : b ≤ 106
    · refine ⟨w141dev056, 89, 1, 106, by omega, by omega, w141dev056_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w141dev010, 89, 107, 355, by omega, by omega, w141dev010_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop181 : b ≤ 181
    · refine ⟨w141dev057, 89, 1, 181, by omega, by omega, w141dev057_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w141dev053, 89, 182, 355, by omega, by omega, w141dev053_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w141triad356 : schedule 2031 2340 9 356 490 54857095628477018 ⟨5734033470727990,18740571442509304,714886138727725⟩ 25835893535766488 6 w141dev084 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w141dev084_broad_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop3 : b ≤ 3
    · refine ⟨w141dev012, 90, 1, 3, by omega, by omega, w141dev012_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop6 : b ≤ 6
    · refine ⟨w141dev058, 90, 4, 6, by omega, by omega, w141dev058_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop8 : b ≤ 8
    · refine ⟨w141dev059, 89, 7, 8, by omega, by omega, w141dev059_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop10 : b ≤ 10
    · refine ⟨w141dev060, 89, 9, 10, by omega, by omega, w141dev060_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop13 : b ≤ 13
    · refine ⟨w141dev061, 89, 11, 13, by omega, by omega, w141dev061_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop18 : b ≤ 18
    · refine ⟨w141dev062, 89, 14, 18, by omega, by omega, w141dev062_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop23 : b ≤ 23
    · refine ⟨w141dev063, 89, 19, 23, by omega, by omega, w141dev063_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop31 : b ≤ 31
    · refine ⟨w141dev064, 89, 24, 31, by omega, by omega, w141dev064_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop37 : b ≤ 37
    · refine ⟨w141dev065, 89, 32, 37, by omega, by omega, w141dev065_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop42 : b ≤ 42
    · refine ⟨w141dev066, 89, 38, 42, by omega, by omega, w141dev066_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop53 : b ≤ 53
    · refine ⟨w141dev067, 89, 43, 53, by omega, by omega, w141dev067_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop64 : b ≤ 64
    · refine ⟨w141dev068, 89, 54, 64, by omega, by omega, w141dev068_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop73 : b ≤ 73
    · refine ⟨w141dev069, 89, 65, 73, by omega, by omega, w141dev069_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop82 : b ≤ 82
    · refine ⟨w141dev070, 89, 74, 82, by omega, by omega, w141dev070_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop84 : b ≤ 84
    · refine ⟨w141dev071, 89, 83, 84, by omega, by omega, w141dev071_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop96 : b ≤ 96
    · refine ⟨w141dev072, 89, 85, 96, by omega, by omega, w141dev072_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop119 : b ≤ 119
    · refine ⟨w141dev073, 89, 97, 119, by omega, by omega, w141dev073_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop174 : b ≤ 174
    · refine ⟨w141dev074, 89, 120, 174, by omega, by omega, w141dev074_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop211 : b ≤ 211
    · refine ⟨w141dev075, 89, 175, 211, by omega, by omega, w141dev075_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop344 : b ≤ 344
    · refine ⟨w141dev076, 89, 212, 344, by omega, by omega, w141dev076_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop433 : b ≤ 433
    · refine ⟨w141dev077, 89, 345, 433, by omega, by omega, w141dev077_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w141dev078, 89, 434, 490, by omega, by omega, w141dev078_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop13 : b ≤ 13
    · refine ⟨w141dev079, 89, 1, 13, by omega, by omega, w141dev079_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop35 : b ≤ 35
    · refine ⟨w141dev062, 89, 14, 35, by omega, by omega, w141dev062_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop81 : b ≤ 81
    · refine ⟨w141dev080, 89, 36, 81, by omega, by omega, w141dev080_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop159 : b ≤ 159
    · refine ⟨w141dev071, 89, 82, 159, by omega, by omega, w141dev071_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop369 : b ≤ 369
    · refine ⟨w141dev075, 89, 160, 369, by omega, by omega, w141dev075_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w141dev077, 89, 370, 490, by omega, by omega, w141dev077_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop42 : b ≤ 42
    · refine ⟨w141dev081, 89, 1, 42, by omega, by omega, w141dev081_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop148 : b ≤ 148
    · refine ⟨w141dev067, 89, 43, 148, by omega, by omega, w141dev067_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w141dev075, 89, 149, 490, by omega, by omega, w141dev075_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop79 : b ≤ 79
    · refine ⟨w141dev082, 89, 1, 79, by omega, by omega, w141dev082_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop277 : b ≤ 277
    · refine ⟨w141dev083, 89, 80, 277, by omega, by omega, w141dev083_broad_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w141dev076, 89, 278, 490, by omega, by omega, w141dev076_broad_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

theorem projected2031_9_2340_7045 {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179002 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3429)
    (hl : 2031 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2340)
    (hp : Triad p 9 a) (ha : p.degreeOf 3 = a) (hpos : 1 ≤ a) (hmax : a ≤ 490)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 54857095628477018 := by
  by_cases hlast37 : a ≤ 37
  · exact schedule_count hlo hhi hl hh w141triad1 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast60 : a ≤ 60
  · exact schedule_count hlo hhi hl hh w141triad38 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast89 : a ≤ 89
  · exact schedule_count hlo hhi hl hh w141triad61 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast140 : a ≤ 140
  · exact schedule_count hlo hhi hl hh w141triad90 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast235 : a ≤ 235
  · exact schedule_count hlo hhi hl hh w141triad141 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast355 : a ≤ 355
  · exact schedule_count hlo hhi hl hh w141triad236 hp ha hpos (by omega) (by omega) hs hz
  exact schedule_count hlo hhi hl hh w141triad356 hp ha hpos (by omega) (by omega) hs hz

#print axioms projected2031_9_2340_7045

end Koala7039.Projection

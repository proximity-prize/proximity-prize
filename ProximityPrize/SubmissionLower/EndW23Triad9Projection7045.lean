import ProximityPrize.SubmissionLower.W23Triad9ProjectionDevices7045PartBundle000
import ProximityPrize.SubmissionLower.EndScaledFund7045

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem w23Triad9triad1 : schedule 3350 3439 9 1 37 24140000000000000 ⟨3113115861710332,46823173638671877,32009075573836⟩ 0 1 w23Triad9dev011 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w23Triad9dev011_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w23Triad9dev001, 89, 1, 1, by omega, by omega, w23Triad9dev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop9 : b ≤ 9
    · refine ⟨w23Triad9dev002, 89, 2, 9, by omega, by omega, w23Triad9dev002_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop13 : b ≤ 13
    · refine ⟨w23Triad9dev003, 89, 10, 13, by omega, by omega, w23Triad9dev003_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop19 : b ≤ 19
    · refine ⟨w23Triad9dev004, 89, 14, 19, by omega, by omega, w23Triad9dev004_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop27 : b ≤ 27
    · refine ⟨w23Triad9dev005, 89, 20, 27, by omega, by omega, w23Triad9dev005_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad9dev006, 89, 28, 37, by omega, by omega, w23Triad9dev006_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop18 : b ≤ 18
    · refine ⟨w23Triad9dev007, 89, 1, 18, by omega, by omega, w23Triad9dev007_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad9dev008, 89, 19, 37, by omega, by omega, w23Triad9dev008_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w23Triad9dev009, 89, 1, 37, by omega, by omega, w23Triad9dev009_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w23Triad9dev010, 89, 1, 37, by omega, by omega, w23Triad9dev010_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w23Triad9triad38 : schedule 3350 3439 9 38 60 24140000000000000 ⟨3113115861710332,46116808455030915,65864581620331⟩ 0 1 w23Triad9dev011 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w23Triad9dev011_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w23Triad9dev001, 89, 1, 1, by omega, by omega, w23Triad9dev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop9 : b ≤ 9
    · refine ⟨w23Triad9dev002, 89, 2, 9, by omega, by omega, w23Triad9dev002_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop13 : b ≤ 13
    · refine ⟨w23Triad9dev003, 89, 10, 13, by omega, by omega, w23Triad9dev003_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop19 : b ≤ 19
    · refine ⟨w23Triad9dev004, 89, 14, 19, by omega, by omega, w23Triad9dev004_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop28 : b ≤ 28
    · refine ⟨w23Triad9dev005, 89, 20, 28, by omega, by omega, w23Triad9dev005_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop40 : b ≤ 40
    · refine ⟨w23Triad9dev012, 89, 29, 40, by omega, by omega, w23Triad9dev012_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop49 : b ≤ 49
    · refine ⟨w23Triad9dev013, 89, 41, 49, by omega, by omega, w23Triad9dev013_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad9dev014, 89, 50, 60, by omega, by omega, w23Triad9dev014_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop18 : b ≤ 18
    · refine ⟨w23Triad9dev007, 89, 1, 18, by omega, by omega, w23Triad9dev007_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop53 : b ≤ 53
    · refine ⟨w23Triad9dev015, 89, 19, 53, by omega, by omega, w23Triad9dev015_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad9dev014, 89, 54, 60, by omega, by omega, w23Triad9dev014_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w23Triad9dev009, 89, 1, 60, by omega, by omega, w23Triad9dev009_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w23Triad9dev010, 89, 1, 60, by omega, by omega, w23Triad9dev010_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w23Triad9triad61 : schedule 3350 3439 9 61 89 24140000000000000 ⟨3113115861710332,36869570045862534,460660114241228⟩ 0 1 w23Triad9dev023 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w23Triad9dev023_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w23Triad9dev001, 89, 1, 1, by omega, by omega, w23Triad9dev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop7 : b ≤ 7
    · refine ⟨w23Triad9dev002, 89, 2, 7, by omega, by omega, w23Triad9dev002_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop14 : b ≤ 14
    · refine ⟨w23Triad9dev016, 89, 8, 14, by omega, by omega, w23Triad9dev016_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop33 : b ≤ 33
    · refine ⟨w23Triad9dev017, 89, 15, 33, by omega, by omega, w23Triad9dev017_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad9dev018, 89, 34, 89, by omega, by omega, w23Triad9dev018_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop30 : b ≤ 30
    · refine ⟨w23Triad9dev019, 89, 1, 30, by omega, by omega, w23Triad9dev019_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad9dev018, 89, 31, 89, by omega, by omega, w23Triad9dev018_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop85 : b ≤ 85
    · refine ⟨w23Triad9dev020, 89, 1, 85, by omega, by omega, w23Triad9dev020_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad9dev021, 89, 86, 89, by omega, by omega, w23Triad9dev021_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w23Triad9dev022, 89, 1, 89, by omega, by omega, w23Triad9dev022_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w23Triad9triad90 : schedule 3350 3439 9 90 140 24140000000000000 ⟨3113115861710332,32113631028686953,428732187401225⟩ 0 1 w23Triad9dev031 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w23Triad9dev031_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w23Triad9dev001, 89, 1, 1, by omega, by omega, w23Triad9dev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop5 : b ≤ 5
    · refine ⟨w23Triad9dev001, 89, 2, 5, by omega, by omega, w23Triad9dev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop11 : b ≤ 11
    · refine ⟨w23Triad9dev024, 89, 6, 11, by omega, by omega, w23Triad9dev024_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop30 : b ≤ 30
    · refine ⟨w23Triad9dev025, 89, 12, 30, by omega, by omega, w23Triad9dev025_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop120 : b ≤ 120
    · refine ⟨w23Triad9dev026, 89, 31, 120, by omega, by omega, w23Triad9dev026_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad9dev027, 89, 121, 140, by omega, by omega, w23Triad9dev027_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop38 : b ≤ 38
    · refine ⟨w23Triad9dev028, 89, 1, 38, by omega, by omega, w23Triad9dev028_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad9dev026, 89, 39, 140, by omega, by omega, w23Triad9dev026_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop123 : b ≤ 123
    · refine ⟨w23Triad9dev029, 89, 1, 123, by omega, by omega, w23Triad9dev029_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad9dev027, 89, 124, 140, by omega, by omega, w23Triad9dev027_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w23Triad9dev030, 89, 1, 140, by omega, by omega, w23Triad9dev030_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w23Triad9triad141 : schedule 3350 3439 9 141 235 24140000000000000 ⟨3113115861710332,29886874239823578,293317163368617⟩ 0 1 w23Triad9dev040 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w23Triad9dev040_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w23Triad9dev001, 89, 1, 1, by omega, by omega, w23Triad9dev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop4 : b ≤ 4
    · refine ⟨w23Triad9dev001, 89, 2, 4, by omega, by omega, w23Triad9dev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop10 : b ≤ 10
    · refine ⟨w23Triad9dev032, 89, 5, 10, by omega, by omega, w23Triad9dev032_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop28 : b ≤ 28
    · refine ⟨w23Triad9dev033, 89, 11, 28, by omega, by omega, w23Triad9dev033_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop95 : b ≤ 95
    · refine ⟨w23Triad9dev034, 89, 29, 95, by omega, by omega, w23Triad9dev034_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad9dev035, 89, 96, 235, by omega, by omega, w23Triad9dev035_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop40 : b ≤ 40
    · refine ⟨w23Triad9dev036, 89, 1, 40, by omega, by omega, w23Triad9dev036_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad9dev037, 89, 41, 235, by omega, by omega, w23Triad9dev037_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop142 : b ≤ 142
    · refine ⟨w23Triad9dev038, 89, 1, 142, by omega, by omega, w23Triad9dev038_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad9dev035, 89, 143, 235, by omega, by omega, w23Triad9dev035_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w23Triad9dev039, 89, 1, 235, by omega, by omega, w23Triad9dev039_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w23Triad9triad236 : schedule 3350 3439 9 236 355 24140000000000000 ⟨3523819941842913,14260186751874370,290480820795589⟩ 21333622598733980 5 w23Triad9dev046 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w23Triad9dev046_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop5 : b ≤ 5
    · refine ⟨w23Triad9dev002, 89, 1, 5, by omega, by omega, w23Triad9dev002_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop9 : b ≤ 9
    · refine ⟨w23Triad9dev041, 89, 6, 9, by omega, by omega, w23Triad9dev041_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop20 : b ≤ 20
    · refine ⟨w23Triad9dev042, 89, 10, 20, by omega, by omega, w23Triad9dev042_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop50 : b ≤ 50
    · refine ⟨w23Triad9dev043, 89, 21, 50, by omega, by omega, w23Triad9dev043_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop140 : b ≤ 140
    · refine ⟨w23Triad9dev044, 89, 51, 140, by omega, by omega, w23Triad9dev044_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad9dev045, 89, 141, 355, by omega, by omega, w23Triad9dev045_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop23 : b ≤ 23
    · refine ⟨w23Triad9dev046, 89, 1, 23, by omega, by omega, w23Triad9dev046_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop106 : b ≤ 106
    · refine ⟨w23Triad9dev047, 89, 24, 106, by omega, by omega, w23Triad9dev047_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad9dev045, 89, 107, 355, by omega, by omega, w23Triad9dev045_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop73 : b ≤ 73
    · refine ⟨w23Triad9dev048, 89, 1, 73, by omega, by omega, w23Triad9dev048_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad9dev044, 89, 74, 355, by omega, by omega, w23Triad9dev044_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop162 : b ≤ 162
    · refine ⟨w23Triad9dev049, 89, 1, 162, by omega, by omega, w23Triad9dev049_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad9dev045, 89, 163, 355, by omega, by omega, w23Triad9dev045_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w23Triad9triad356 : schedule 3350 3439 9 356 490 24140000000000000 ⟨2936523294170720,12914641532138526,258706002422472⟩ 13054596683527455 3 w23Triad9dev057 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w23Triad9dev057_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop3 : b ≤ 3
    · refine ⟨w23Triad9dev001, 89, 1, 3, by omega, by omega, w23Triad9dev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop4 : b ≤ 4
    · refine ⟨w23Triad9dev050, 89, 4, 4, by omega, by omega, w23Triad9dev050_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop6 : b ≤ 6
    · refine ⟨w23Triad9dev051, 89, 5, 6, by omega, by omega, w23Triad9dev051_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop12 : b ≤ 12
    · refine ⟨w23Triad9dev052, 89, 7, 12, by omega, by omega, w23Triad9dev052_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop25 : b ≤ 25
    · refine ⟨w23Triad9dev053, 89, 13, 25, by omega, by omega, w23Triad9dev053_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop47 : b ≤ 47
    · refine ⟨w23Triad9dev054, 89, 26, 47, by omega, by omega, w23Triad9dev054_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop98 : b ≤ 98
    · refine ⟨w23Triad9dev055, 89, 48, 98, by omega, by omega, w23Triad9dev055_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop229 : b ≤ 229
    · refine ⟨w23Triad9dev045, 89, 99, 229, by omega, by omega, w23Triad9dev045_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad9dev056, 89, 230, 490, by omega, by omega, w23Triad9dev056_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop20 : b ≤ 20
    · refine ⟨w23Triad9dev057, 89, 1, 20, by omega, by omega, w23Triad9dev057_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop84 : b ≤ 84
    · refine ⟨w23Triad9dev058, 89, 21, 84, by omega, by omega, w23Triad9dev058_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop263 : b ≤ 263
    · refine ⟨w23Triad9dev059, 89, 85, 263, by omega, by omega, w23Triad9dev059_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad9dev056, 89, 264, 490, by omega, by omega, w23Triad9dev056_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop81 : b ≤ 81
    · refine ⟨w23Triad9dev060, 89, 1, 81, by omega, by omega, w23Triad9dev060_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop362 : b ≤ 362
    · refine ⟨w23Triad9dev059, 89, 82, 362, by omega, by omega, w23Triad9dev059_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad9dev056, 89, 363, 490, by omega, by omega, w23Triad9dev056_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop142 : b ≤ 142
    · refine ⟨w23Triad9dev061, 89, 1, 142, by omega, by omega, w23Triad9dev061_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad9dev056, 89, 143, 490, by omega, by omega, w23Triad9dev056_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

theorem projected3350_triad9_3439_7045 {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179002 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3439)
    (hl : 3350 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3439)
    (hp : Triad p 9 a) (ha : p.degreeOf 3 = a) (hpos : 1 ≤ a) (hmax : a ≤ 490)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 24140000000000000 := by
  by_cases hlast37 : a ≤ 37
  · exact schedule_count_end7045 hlo hhi hl hh w23Triad9triad1 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast60 : a ≤ 60
  · exact schedule_count_end7045 hlo hhi hl hh w23Triad9triad38 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast89 : a ≤ 89
  · exact schedule_count_end7045 hlo hhi hl hh w23Triad9triad61 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast140 : a ≤ 140
  · exact schedule_count_end7045 hlo hhi hl hh w23Triad9triad90 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast235 : a ≤ 235
  · exact schedule_count_end7045 hlo hhi hl hh w23Triad9triad141 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast355 : a ≤ 355
  · exact schedule_count_end7045 hlo hhi hl hh w23Triad9triad236 hp ha hpos (by omega) (by omega) hs hz
  exact schedule_count_end7045 hlo hhi hl hh w23Triad9triad356 hp ha hpos (by omega) (by omega) hs hz

#print axioms projected3350_triad9_3439_7045

end Koala7039.Projection

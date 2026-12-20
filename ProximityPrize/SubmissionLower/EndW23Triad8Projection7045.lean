import ProximityPrize.SubmissionLower.W23Triad8ProjectionDevices7045PartBundle000
import ProximityPrize.SubmissionLower.EndScaledFund7045

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem w23Triad8triad1 : schedule 3350 3439 8 1 37 22240000000000000 ⟨3113115861710332,43619757522069183,33087350974685⟩ 0 1 w23Triad8dev011 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w23Triad8dev011_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w23Triad8dev001, 89, 1, 1, by omega, by omega, w23Triad8dev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop9 : b ≤ 9
    · refine ⟨w23Triad8dev002, 89, 2, 9, by omega, by omega, w23Triad8dev002_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop13 : b ≤ 13
    · refine ⟨w23Triad8dev003, 89, 10, 13, by omega, by omega, w23Triad8dev003_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop19 : b ≤ 19
    · refine ⟨w23Triad8dev004, 89, 14, 19, by omega, by omega, w23Triad8dev004_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop27 : b ≤ 27
    · refine ⟨w23Triad8dev005, 89, 20, 27, by omega, by omega, w23Triad8dev005_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad8dev006, 89, 28, 37, by omega, by omega, w23Triad8dev006_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop18 : b ≤ 18
    · refine ⟨w23Triad8dev007, 89, 1, 18, by omega, by omega, w23Triad8dev007_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad8dev008, 89, 19, 37, by omega, by omega, w23Triad8dev008_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w23Triad8dev009, 89, 1, 37, by omega, by omega, w23Triad8dev009_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w23Triad8dev010, 89, 1, 37, by omega, by omega, w23Triad8dev010_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w23Triad8triad38 : schedule 3350 3439 8 38 60 22240000000000000 ⟨3113115861710332,42890514781914316,67298304848784⟩ 0 1 w23Triad8dev011 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w23Triad8dev011_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w23Triad8dev001, 89, 1, 1, by omega, by omega, w23Triad8dev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop9 : b ≤ 9
    · refine ⟨w23Triad8dev002, 89, 2, 9, by omega, by omega, w23Triad8dev002_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop13 : b ≤ 13
    · refine ⟨w23Triad8dev003, 89, 10, 13, by omega, by omega, w23Triad8dev003_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop19 : b ≤ 19
    · refine ⟨w23Triad8dev004, 89, 14, 19, by omega, by omega, w23Triad8dev004_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop28 : b ≤ 28
    · refine ⟨w23Triad8dev005, 89, 20, 28, by omega, by omega, w23Triad8dev005_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop39 : b ≤ 39
    · refine ⟨w23Triad8dev012, 89, 29, 39, by omega, by omega, w23Triad8dev012_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop50 : b ≤ 50
    · refine ⟨w23Triad8dev013, 89, 40, 50, by omega, by omega, w23Triad8dev013_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad8dev014, 89, 51, 60, by omega, by omega, w23Triad8dev014_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop18 : b ≤ 18
    · refine ⟨w23Triad8dev007, 89, 1, 18, by omega, by omega, w23Triad8dev007_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop53 : b ≤ 53
    · refine ⟨w23Triad8dev015, 89, 19, 53, by omega, by omega, w23Triad8dev015_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad8dev014, 89, 54, 60, by omega, by omega, w23Triad8dev014_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w23Triad8dev009, 89, 1, 60, by omega, by omega, w23Triad8dev009_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w23Triad8dev010, 89, 1, 60, by omega, by omega, w23Triad8dev010_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w23Triad8triad61 : schedule 3350 3439 8 61 89 22240000000000000 ⟨3113115861710332,34437727984724877,426430900398208⟩ 0 1 w23Triad8dev023 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w23Triad8dev023_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w23Triad8dev001, 89, 1, 1, by omega, by omega, w23Triad8dev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop7 : b ≤ 7
    · refine ⟨w23Triad8dev002, 89, 2, 7, by omega, by omega, w23Triad8dev002_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop14 : b ≤ 14
    · refine ⟨w23Triad8dev016, 89, 8, 14, by omega, by omega, w23Triad8dev016_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop34 : b ≤ 34
    · refine ⟨w23Triad8dev017, 89, 15, 34, by omega, by omega, w23Triad8dev017_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad8dev018, 89, 35, 89, by omega, by omega, w23Triad8dev018_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop30 : b ≤ 30
    · refine ⟨w23Triad8dev019, 89, 1, 30, by omega, by omega, w23Triad8dev019_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad8dev018, 89, 31, 89, by omega, by omega, w23Triad8dev018_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop87 : b ≤ 87
    · refine ⟨w23Triad8dev020, 89, 1, 87, by omega, by omega, w23Triad8dev020_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad8dev021, 89, 88, 89, by omega, by omega, w23Triad8dev021_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w23Triad8dev022, 89, 1, 89, by omega, by omega, w23Triad8dev022_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w23Triad8triad90 : schedule 3350 3439 8 90 140 22240000000000000 ⟨3113115861710331,29941320411458726,399557003060751⟩ 0 1 w23Triad8dev031 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w23Triad8dev031_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w23Triad8dev001, 89, 1, 1, by omega, by omega, w23Triad8dev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop5 : b ≤ 5
    · refine ⟨w23Triad8dev001, 89, 2, 5, by omega, by omega, w23Triad8dev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop11 : b ≤ 11
    · refine ⟨w23Triad8dev024, 89, 6, 11, by omega, by omega, w23Triad8dev024_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop30 : b ≤ 30
    · refine ⟨w23Triad8dev025, 89, 12, 30, by omega, by omega, w23Triad8dev025_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop123 : b ≤ 123
    · refine ⟨w23Triad8dev026, 89, 31, 123, by omega, by omega, w23Triad8dev026_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad8dev027, 89, 124, 140, by omega, by omega, w23Triad8dev027_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop38 : b ≤ 38
    · refine ⟨w23Triad8dev028, 89, 1, 38, by omega, by omega, w23Triad8dev028_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad8dev026, 89, 39, 140, by omega, by omega, w23Triad8dev026_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop124 : b ≤ 124
    · refine ⟨w23Triad8dev029, 89, 1, 124, by omega, by omega, w23Triad8dev029_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad8dev027, 89, 125, 140, by omega, by omega, w23Triad8dev027_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w23Triad8dev030, 89, 1, 140, by omega, by omega, w23Triad8dev030_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w23Triad8triad141 : schedule 3350 3439 8 141 235 22240000000000000 ⟨3817334175440389,27886382927447903,228061513440841⟩ 0 1 w23Triad8dev039 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w23Triad8dev039_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w23Triad8dev001, 89, 1, 1, by omega, by omega, w23Triad8dev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop5 : b ≤ 5
    · refine ⟨w23Triad8dev002, 89, 2, 5, by omega, by omega, w23Triad8dev002_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop13 : b ≤ 13
    · refine ⟨w23Triad8dev032, 89, 6, 13, by omega, by omega, w23Triad8dev032_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop43 : b ≤ 43
    · refine ⟨w23Triad8dev033, 89, 14, 43, by omega, by omega, w23Triad8dev033_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop118 : b ≤ 118
    · refine ⟨w23Triad8dev034, 89, 44, 118, by omega, by omega, w23Triad8dev034_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad8dev035, 89, 119, 235, by omega, by omega, w23Triad8dev035_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop40 : b ≤ 40
    · refine ⟨w23Triad8dev036, 89, 1, 40, by omega, by omega, w23Triad8dev036_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop226 : b ≤ 226
    · refine ⟨w23Triad8dev034, 89, 41, 226, by omega, by omega, w23Triad8dev034_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad8dev035, 89, 227, 235, by omega, by omega, w23Triad8dev035_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop136 : b ≤ 136
    · refine ⟨w23Triad8dev037, 89, 1, 136, by omega, by omega, w23Triad8dev037_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad8dev035, 89, 137, 235, by omega, by omega, w23Triad8dev035_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w23Triad8dev038, 89, 1, 235, by omega, by omega, w23Triad8dev038_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w23Triad8triad236 : schedule 3350 3439 8 236 355 22240000000000000 ⟨3537846875030403,13727460404020312,270386163952884⟩ 18435367055183968 5 w23Triad8dev045 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w23Triad8dev045_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop5 : b ≤ 5
    · refine ⟨w23Triad8dev002, 89, 1, 5, by omega, by omega, w23Triad8dev002_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop9 : b ≤ 9
    · refine ⟨w23Triad8dev040, 89, 6, 9, by omega, by omega, w23Triad8dev040_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop21 : b ≤ 21
    · refine ⟨w23Triad8dev041, 89, 10, 21, by omega, by omega, w23Triad8dev041_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop52 : b ≤ 52
    · refine ⟨w23Triad8dev042, 89, 22, 52, by omega, by omega, w23Triad8dev042_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop146 : b ≤ 146
    · refine ⟨w23Triad8dev043, 89, 53, 146, by omega, by omega, w23Triad8dev043_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad8dev044, 89, 147, 355, by omega, by omega, w23Triad8dev044_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop24 : b ≤ 24
    · refine ⟨w23Triad8dev045, 89, 1, 24, by omega, by omega, w23Triad8dev045_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop117 : b ≤ 117
    · refine ⟨w23Triad8dev046, 89, 25, 117, by omega, by omega, w23Triad8dev046_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad8dev044, 89, 118, 355, by omega, by omega, w23Triad8dev044_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop78 : b ≤ 78
    · refine ⟨w23Triad8dev047, 89, 1, 78, by omega, by omega, w23Triad8dev047_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad8dev048, 89, 79, 355, by omega, by omega, w23Triad8dev048_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop170 : b ≤ 170
    · refine ⟨w23Triad8dev049, 89, 1, 170, by omega, by omega, w23Triad8dev049_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad8dev044, 89, 171, 355, by omega, by omega, w23Triad8dev044_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w23Triad8triad356 : schedule 3350 3439 8 356 490 22240000000000000 ⟨2936523294170720,11791355453457572,242437247856424⟩ 12392477323956238 3 w23Triad8dev057 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w23Triad8dev057_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop3 : b ≤ 3
    · refine ⟨w23Triad8dev001, 89, 1, 3, by omega, by omega, w23Triad8dev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop4 : b ≤ 4
    · refine ⟨w23Triad8dev050, 89, 4, 4, by omega, by omega, w23Triad8dev050_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop6 : b ≤ 6
    · refine ⟨w23Triad8dev051, 89, 5, 6, by omega, by omega, w23Triad8dev051_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop12 : b ≤ 12
    · refine ⟨w23Triad8dev052, 89, 7, 12, by omega, by omega, w23Triad8dev052_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop25 : b ≤ 25
    · refine ⟨w23Triad8dev053, 89, 13, 25, by omega, by omega, w23Triad8dev053_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop48 : b ≤ 48
    · refine ⟨w23Triad8dev054, 89, 26, 48, by omega, by omega, w23Triad8dev054_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop99 : b ≤ 99
    · refine ⟨w23Triad8dev055, 89, 49, 99, by omega, by omega, w23Triad8dev055_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop225 : b ≤ 225
    · refine ⟨w23Triad8dev044, 89, 100, 225, by omega, by omega, w23Triad8dev044_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad8dev056, 89, 226, 490, by omega, by omega, w23Triad8dev056_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop20 : b ≤ 20
    · refine ⟨w23Triad8dev057, 89, 1, 20, by omega, by omega, w23Triad8dev057_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop84 : b ≤ 84
    · refine ⟨w23Triad8dev058, 89, 21, 84, by omega, by omega, w23Triad8dev058_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop271 : b ≤ 271
    · refine ⟨w23Triad8dev048, 89, 85, 271, by omega, by omega, w23Triad8dev048_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad8dev056, 89, 272, 490, by omega, by omega, w23Triad8dev056_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop81 : b ≤ 81
    · refine ⟨w23Triad8dev059, 89, 1, 81, by omega, by omega, w23Triad8dev059_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop373 : b ≤ 373
    · refine ⟨w23Triad8dev048, 89, 82, 373, by omega, by omega, w23Triad8dev048_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad8dev056, 89, 374, 490, by omega, by omega, w23Triad8dev056_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop142 : b ≤ 142
    · refine ⟨w23Triad8dev060, 89, 1, 142, by omega, by omega, w23Triad8dev060_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Triad8dev056, 89, 143, 490, by omega, by omega, w23Triad8dev056_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

theorem projected3350_triad8_3439_7045 {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179002 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3439)
    (hl : 3350 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3439)
    (hp : Triad p 8 a) (ha : p.degreeOf 3 = a) (hpos : 1 ≤ a) (hmax : a ≤ 490)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 22240000000000000 := by
  by_cases hlast37 : a ≤ 37
  · exact schedule_count_end7045 hlo hhi hl hh w23Triad8triad1 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast60 : a ≤ 60
  · exact schedule_count_end7045 hlo hhi hl hh w23Triad8triad38 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast89 : a ≤ 89
  · exact schedule_count_end7045 hlo hhi hl hh w23Triad8triad61 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast140 : a ≤ 140
  · exact schedule_count_end7045 hlo hhi hl hh w23Triad8triad90 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast235 : a ≤ 235
  · exact schedule_count_end7045 hlo hhi hl hh w23Triad8triad141 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast355 : a ≤ 355
  · exact schedule_count_end7045 hlo hhi hl hh w23Triad8triad236 hp ha hpos (by omega) (by omega) hs hz
  exact schedule_count_end7045 hlo hhi hl hh w23Triad8triad356 hp ha hpos (by omega) (by omega) hs hz

#print axioms projected3350_triad8_3439_7045

end Koala7039.Projection

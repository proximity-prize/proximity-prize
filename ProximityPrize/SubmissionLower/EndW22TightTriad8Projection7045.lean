import ProximityPrize.SubmissionLower.W22TightTriad8ProjectionDevices7045PartBundle000
import ProximityPrize.SubmissionLower.EndScaledFund7045

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem w22TightTriad8triad1 : schedule 3281 3349 8 1 37 21950000000000000 ⟨3305493084133036,41547356318762703,100761580079695⟩ 0 1 w22TightTriad8dev008 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w22TightTriad8dev008_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w22TightTriad8dev001, 89, 1, 1, by omega, by omega, w22TightTriad8dev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop8 : b ≤ 8
    · refine ⟨w22TightTriad8dev002, 89, 2, 8, by omega, by omega, w22TightTriad8dev002_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop10 : b ≤ 10
    · refine ⟨w22TightTriad8dev003, 89, 9, 10, by omega, by omega, w22TightTriad8dev003_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop12 : b ≤ 12
    · refine ⟨w22TightTriad8dev004, 89, 11, 12, by omega, by omega, w22TightTriad8dev004_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop17 : b ≤ 17
    · refine ⟨w22TightTriad8dev005, 89, 13, 17, by omega, by omega, w22TightTriad8dev005_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop25 : b ≤ 25
    · refine ⟨w22TightTriad8dev006, 89, 18, 25, by omega, by omega, w22TightTriad8dev006_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22TightTriad8dev007, 89, 26, 37, by omega, by omega, w22TightTriad8dev007_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop17 : b ≤ 17
    · refine ⟨w22TightTriad8dev008, 89, 1, 17, by omega, by omega, w22TightTriad8dev008_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22TightTriad8dev006, 89, 18, 37, by omega, by omega, w22TightTriad8dev006_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w22TightTriad8dev009, 89, 1, 37, by omega, by omega, w22TightTriad8dev009_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w22TightTriad8dev010, 89, 1, 37, by omega, by omega, w22TightTriad8dev010_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w22TightTriad8triad38 : schedule 3281 3349 8 38 60 21950000000000000 ⟨3305493084133036,40280183986304354,146614463213035⟩ 0 1 w22TightTriad8dev008 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w22TightTriad8dev008_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w22TightTriad8dev001, 89, 1, 1, by omega, by omega, w22TightTriad8dev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop8 : b ≤ 8
    · refine ⟨w22TightTriad8dev002, 89, 2, 8, by omega, by omega, w22TightTriad8dev002_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop10 : b ≤ 10
    · refine ⟨w22TightTriad8dev003, 89, 9, 10, by omega, by omega, w22TightTriad8dev003_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop12 : b ≤ 12
    · refine ⟨w22TightTriad8dev004, 89, 11, 12, by omega, by omega, w22TightTriad8dev004_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop17 : b ≤ 17
    · refine ⟨w22TightTriad8dev005, 89, 13, 17, by omega, by omega, w22TightTriad8dev005_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop25 : b ≤ 25
    · refine ⟨w22TightTriad8dev006, 89, 18, 25, by omega, by omega, w22TightTriad8dev006_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop37 : b ≤ 37
    · refine ⟨w22TightTriad8dev007, 89, 26, 37, by omega, by omega, w22TightTriad8dev007_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop44 : b ≤ 44
    · refine ⟨w22TightTriad8dev011, 89, 38, 44, by omega, by omega, w22TightTriad8dev011_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop53 : b ≤ 53
    · refine ⟨w22TightTriad8dev012, 89, 45, 53, by omega, by omega, w22TightTriad8dev012_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22TightTriad8dev013, 89, 54, 60, by omega, by omega, w22TightTriad8dev013_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop17 : b ≤ 17
    · refine ⟨w22TightTriad8dev008, 89, 1, 17, by omega, by omega, w22TightTriad8dev008_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop50 : b ≤ 50
    · refine ⟨w22TightTriad8dev006, 89, 18, 50, by omega, by omega, w22TightTriad8dev006_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22TightTriad8dev014, 89, 51, 60, by omega, by omega, w22TightTriad8dev014_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w22TightTriad8dev015, 89, 1, 60, by omega, by omega, w22TightTriad8dev015_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w22TightTriad8dev010, 89, 1, 60, by omega, by omega, w22TightTriad8dev010_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w22TightTriad8triad61 : schedule 3281 3349 8 61 89 21950000000000000 ⟨3305493084133036,36396252370507036,239556582986166⟩ 3012058370202625 1 w22TightTriad8dev023 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w22TightTriad8dev023_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w22TightTriad8dev001, 89, 1, 1, by omega, by omega, w22TightTriad8dev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop7 : b ≤ 7
    · refine ⟨w22TightTriad8dev002, 89, 2, 7, by omega, by omega, w22TightTriad8dev002_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop14 : b ≤ 14
    · refine ⟨w22TightTriad8dev016, 89, 8, 14, by omega, by omega, w22TightTriad8dev016_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop30 : b ≤ 30
    · refine ⟨w22TightTriad8dev017, 89, 15, 30, by omega, by omega, w22TightTriad8dev017_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop69 : b ≤ 69
    · refine ⟨w22TightTriad8dev018, 89, 31, 69, by omega, by omega, w22TightTriad8dev018_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22TightTriad8dev019, 89, 70, 89, by omega, by omega, w22TightTriad8dev019_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop29 : b ≤ 29
    · refine ⟨w22TightTriad8dev020, 89, 1, 29, by omega, by omega, w22TightTriad8dev020_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22TightTriad8dev018, 89, 30, 89, by omega, by omega, w22TightTriad8dev018_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop77 : b ≤ 77
    · refine ⟨w22TightTriad8dev021, 89, 1, 77, by omega, by omega, w22TightTriad8dev021_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22TightTriad8dev019, 89, 78, 89, by omega, by omega, w22TightTriad8dev019_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w22TightTriad8dev022, 89, 1, 89, by omega, by omega, w22TightTriad8dev022_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w22TightTriad8triad90 : schedule 3281 3349 8 90 140 21950000000000000 ⟨3617492334450994,32728106314966651,245179926595454⟩ 0 1 w22TightTriad8dev032 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w22TightTriad8dev032_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w22TightTriad8dev001, 89, 1, 1, by omega, by omega, w22TightTriad8dev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop6 : b ≤ 6
    · refine ⟨w22TightTriad8dev002, 89, 2, 6, by omega, by omega, w22TightTriad8dev002_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop12 : b ≤ 12
    · refine ⟨w22TightTriad8dev024, 89, 7, 12, by omega, by omega, w22TightTriad8dev024_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop29 : b ≤ 29
    · refine ⟨w22TightTriad8dev025, 89, 13, 29, by omega, by omega, w22TightTriad8dev025_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop74 : b ≤ 74
    · refine ⟨w22TightTriad8dev026, 89, 30, 74, by omega, by omega, w22TightTriad8dev026_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22TightTriad8dev027, 89, 75, 140, by omega, by omega, w22TightTriad8dev027_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop37 : b ≤ 37
    · refine ⟨w22TightTriad8dev028, 89, 1, 37, by omega, by omega, w22TightTriad8dev028_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22TightTriad8dev029, 89, 38, 140, by omega, by omega, w22TightTriad8dev029_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop110 : b ≤ 110
    · refine ⟨w22TightTriad8dev030, 89, 1, 110, by omega, by omega, w22TightTriad8dev030_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22TightTriad8dev027, 89, 111, 140, by omega, by omega, w22TightTriad8dev027_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w22TightTriad8dev031, 89, 1, 140, by omega, by omega, w22TightTriad8dev031_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w22TightTriad8triad141 : schedule 3281 3349 8 141 235 21950000000000000 ⟨3060061653156061,29516598135276565,236309287921480⟩ 0 1 w22TightTriad8dev042 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w22TightTriad8dev042_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w22TightTriad8dev001, 89, 1, 1, by omega, by omega, w22TightTriad8dev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop4 : b ≤ 4
    · refine ⟨w22TightTriad8dev033, 89, 2, 4, by omega, by omega, w22TightTriad8dev033_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop10 : b ≤ 10
    · refine ⟨w22TightTriad8dev034, 89, 5, 10, by omega, by omega, w22TightTriad8dev034_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop28 : b ≤ 28
    · refine ⟨w22TightTriad8dev035, 89, 11, 28, by omega, by omega, w22TightTriad8dev035_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop90 : b ≤ 90
    · refine ⟨w22TightTriad8dev036, 89, 29, 90, by omega, by omega, w22TightTriad8dev036_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22TightTriad8dev037, 89, 91, 235, by omega, by omega, w22TightTriad8dev037_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop41 : b ≤ 41
    · refine ⟨w22TightTriad8dev038, 89, 1, 41, by omega, by omega, w22TightTriad8dev038_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22TightTriad8dev039, 89, 42, 235, by omega, by omega, w22TightTriad8dev039_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop135 : b ≤ 135
    · refine ⟨w22TightTriad8dev040, 89, 1, 135, by omega, by omega, w22TightTriad8dev040_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22TightTriad8dev037, 89, 136, 235, by omega, by omega, w22TightTriad8dev037_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w22TightTriad8dev041, 89, 1, 235, by omega, by omega, w22TightTriad8dev041_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w22TightTriad8triad236 : schedule 3281 3349 8 236 355 21950000000000000 ⟨3523358648091103,13064360522029985,270601887799326⟩ 18328508021747868 5 w22TightTriad8dev049 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w22TightTriad8dev049_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop5 : b ≤ 5
    · refine ⟨w22TightTriad8dev002, 89, 1, 5, by omega, by omega, w22TightTriad8dev002_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop8 : b ≤ 8
    · refine ⟨w22TightTriad8dev043, 89, 6, 8, by omega, by omega, w22TightTriad8dev043_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop15 : b ≤ 15
    · refine ⟨w22TightTriad8dev044, 89, 9, 15, by omega, by omega, w22TightTriad8dev044_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop31 : b ≤ 31
    · refine ⟨w22TightTriad8dev045, 89, 16, 31, by omega, by omega, w22TightTriad8dev045_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop68 : b ≤ 68
    · refine ⟨w22TightTriad8dev046, 89, 32, 68, by omega, by omega, w22TightTriad8dev046_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop164 : b ≤ 164
    · refine ⟨w22TightTriad8dev047, 89, 69, 164, by omega, by omega, w22TightTriad8dev047_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22TightTriad8dev048, 89, 165, 355, by omega, by omega, w22TightTriad8dev048_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop22 : b ≤ 22
    · refine ⟨w22TightTriad8dev049, 89, 1, 22, by omega, by omega, w22TightTriad8dev049_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop96 : b ≤ 96
    · refine ⟨w22TightTriad8dev050, 89, 23, 96, by omega, by omega, w22TightTriad8dev050_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22TightTriad8dev051, 89, 97, 355, by omega, by omega, w22TightTriad8dev051_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop66 : b ≤ 66
    · refine ⟨w22TightTriad8dev052, 89, 1, 66, by omega, by omega, w22TightTriad8dev052_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22TightTriad8dev053, 89, 67, 355, by omega, by omega, w22TightTriad8dev053_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop158 : b ≤ 158
    · refine ⟨w22TightTriad8dev054, 89, 1, 158, by omega, by omega, w22TightTriad8dev054_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22TightTriad8dev048, 89, 159, 355, by omega, by omega, w22TightTriad8dev048_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w22TightTriad8triad356 : schedule 3281 3349 8 356 490 21950000000000000 ⟨3060061653156060,10000000000000000,245719682244028⟩ 13095167474320178 5 w22TightTriad8dev064 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w22TightTriad8dev064_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop3 : b ≤ 3
    · refine ⟨w22TightTriad8dev033, 89, 1, 3, by omega, by omega, w22TightTriad8dev033_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop5 : b ≤ 5
    · refine ⟨w22TightTriad8dev055, 89, 4, 5, by omega, by omega, w22TightTriad8dev055_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop7 : b ≤ 7
    · refine ⟨w22TightTriad8dev056, 89, 6, 7, by omega, by omega, w22TightTriad8dev056_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop11 : b ≤ 11
    · refine ⟨w22TightTriad8dev057, 89, 8, 11, by omega, by omega, w22TightTriad8dev057_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop19 : b ≤ 19
    · refine ⟨w22TightTriad8dev058, 89, 12, 19, by omega, by omega, w22TightTriad8dev058_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop33 : b ≤ 33
    · refine ⟨w22TightTriad8dev059, 89, 20, 33, by omega, by omega, w22TightTriad8dev059_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop56 : b ≤ 56
    · refine ⟨w22TightTriad8dev060, 89, 34, 56, by omega, by omega, w22TightTriad8dev060_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop93 : b ≤ 93
    · refine ⟨w22TightTriad8dev061, 89, 57, 93, by omega, by omega, w22TightTriad8dev061_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop133 : b ≤ 133
    · refine ⟨w22TightTriad8dev051, 89, 94, 133, by omega, by omega, w22TightTriad8dev051_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop272 : b ≤ 272
    · refine ⟨w22TightTriad8dev062, 89, 134, 272, by omega, by omega, w22TightTriad8dev062_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22TightTriad8dev063, 89, 273, 490, by omega, by omega, w22TightTriad8dev063_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop17 : b ≤ 17
    · refine ⟨w22TightTriad8dev064, 89, 1, 17, by omega, by omega, w22TightTriad8dev064_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop58 : b ≤ 58
    · refine ⟨w22TightTriad8dev065, 89, 18, 58, by omega, by omega, w22TightTriad8dev065_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop173 : b ≤ 173
    · refine ⟨w22TightTriad8dev061, 89, 59, 173, by omega, by omega, w22TightTriad8dev061_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop451 : b ≤ 451
    · refine ⟨w22TightTriad8dev062, 89, 174, 451, by omega, by omega, w22TightTriad8dev062_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22TightTriad8dev063, 89, 452, 490, by omega, by omega, w22TightTriad8dev063_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop67 : b ≤ 67
    · refine ⟨w22TightTriad8dev066, 89, 1, 67, by omega, by omega, w22TightTriad8dev066_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop308 : b ≤ 308
    · refine ⟨w22TightTriad8dev067, 89, 68, 308, by omega, by omega, w22TightTriad8dev067_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22TightTriad8dev063, 89, 309, 490, by omega, by omega, w22TightTriad8dev063_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop119 : b ≤ 119
    · refine ⟨w22TightTriad8dev068, 89, 1, 119, by omega, by omega, w22TightTriad8dev068_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22TightTriad8dev048, 89, 120, 490, by omega, by omega, w22TightTriad8dev048_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

theorem projected3281_triad8_3349_7045 {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179002 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3439)
    (hl : 3281 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3349)
    (hp : Triad p 8 a) (ha : p.degreeOf 3 = a) (hpos : 1 ≤ a) (hmax : a ≤ 490)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 21950000000000000 := by
  by_cases hlast37 : a ≤ 37
  · exact schedule_count_end7045 hlo hhi hl hh w22TightTriad8triad1 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast60 : a ≤ 60
  · exact schedule_count_end7045 hlo hhi hl hh w22TightTriad8triad38 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast89 : a ≤ 89
  · exact schedule_count_end7045 hlo hhi hl hh w22TightTriad8triad61 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast140 : a ≤ 140
  · exact schedule_count_end7045 hlo hhi hl hh w22TightTriad8triad90 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast235 : a ≤ 235
  · exact schedule_count_end7045 hlo hhi hl hh w22TightTriad8triad141 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast355 : a ≤ 355
  · exact schedule_count_end7045 hlo hhi hl hh w22TightTriad8triad236 hp ha hpos (by omega) (by omega) hs hz
  exact schedule_count_end7045 hlo hhi hl hh w22TightTriad8triad356 hp ha hpos (by omega) (by omega) hs hz

#print axioms projected3281_triad8_3349_7045

end Koala7039.Projection

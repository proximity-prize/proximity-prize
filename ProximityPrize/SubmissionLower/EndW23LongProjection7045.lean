import ProximityPrize.SubmissionLower.W23LongProjectionDevices7045PartBundle000
import ProximityPrize.SubmissionLower.EndScaledFund7045

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem w23Longtriad1 : schedule 3350 3439 11 1 37 26670000000000000 ⟨3244879856704840,49546880752298360,10000000000000⟩ 0 1 w23Longdev009 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w23Longdev009_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w23Longdev001, 89, 1, 1, by omega, by omega, w23Longdev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop8 : b ≤ 8
    · refine ⟨w23Longdev002, 89, 2, 8, by omega, by omega, w23Longdev002_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop10 : b ≤ 10
    · refine ⟨w23Longdev003, 89, 9, 10, by omega, by omega, w23Longdev003_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop13 : b ≤ 13
    · refine ⟨w23Longdev004, 89, 11, 13, by omega, by omega, w23Longdev004_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop17 : b ≤ 17
    · refine ⟨w23Longdev005, 89, 14, 17, by omega, by omega, w23Longdev005_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop23 : b ≤ 23
    · refine ⟨w23Longdev006, 89, 18, 23, by omega, by omega, w23Longdev006_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop31 : b ≤ 31
    · refine ⟨w23Longdev007, 89, 24, 31, by omega, by omega, w23Longdev007_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Longdev008, 89, 32, 37, by omega, by omega, w23Longdev008_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop17 : b ≤ 17
    · refine ⟨w23Longdev009, 89, 1, 17, by omega, by omega, w23Longdev009_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Longdev006, 89, 18, 37, by omega, by omega, w23Longdev006_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w23Longdev010, 89, 1, 37, by omega, by omega, w23Longdev010_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w23Longdev011, 89, 1, 37, by omega, by omega, w23Longdev011_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w23Longtriad38 : schedule 3350 3439 11 38 60 26670000000000000 ⟨3113115861710332,48230569524054906,132193714347475⟩ 470665947009993 1 w23Longdev009 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w23Longdev009_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w23Longdev001, 89, 1, 1, by omega, by omega, w23Longdev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop8 : b ≤ 8
    · refine ⟨w23Longdev002, 89, 2, 8, by omega, by omega, w23Longdev002_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop10 : b ≤ 10
    · refine ⟨w23Longdev003, 89, 9, 10, by omega, by omega, w23Longdev003_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop13 : b ≤ 13
    · refine ⟨w23Longdev004, 89, 11, 13, by omega, by omega, w23Longdev004_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop17 : b ≤ 17
    · refine ⟨w23Longdev005, 89, 14, 17, by omega, by omega, w23Longdev005_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop23 : b ≤ 23
    · refine ⟨w23Longdev006, 89, 18, 23, by omega, by omega, w23Longdev006_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop32 : b ≤ 32
    · refine ⟨w23Longdev007, 89, 24, 32, by omega, by omega, w23Longdev007_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop42 : b ≤ 42
    · refine ⟨w23Longdev008, 89, 33, 42, by omega, by omega, w23Longdev008_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop50 : b ≤ 50
    · refine ⟨w23Longdev012, 89, 43, 50, by omega, by omega, w23Longdev012_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Longdev013, 89, 51, 60, by omega, by omega, w23Longdev013_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop17 : b ≤ 17
    · refine ⟨w23Longdev009, 89, 1, 17, by omega, by omega, w23Longdev009_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop46 : b ≤ 46
    · refine ⟨w23Longdev006, 89, 18, 46, by omega, by omega, w23Longdev006_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Longdev014, 89, 47, 60, by omega, by omega, w23Longdev014_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w23Longdev015, 89, 1, 60, by omega, by omega, w23Longdev015_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w23Longdev011, 89, 1, 60, by omega, by omega, w23Longdev011_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w23Longtriad61 : schedule 3350 3439 11 61 89 26670000000000000 ⟨3113115861710332,41075038701899726,416004630297519⟩ 0 1 w23Longdev024 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w23Longdev024_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w23Longdev001, 89, 1, 1, by omega, by omega, w23Longdev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop6 : b ≤ 6
    · refine ⟨w23Longdev001, 89, 2, 6, by omega, by omega, w23Longdev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop11 : b ≤ 11
    · refine ⟨w23Longdev016, 89, 7, 11, by omega, by omega, w23Longdev016_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop25 : b ≤ 25
    · refine ⟨w23Longdev017, 89, 12, 25, by omega, by omega, w23Longdev017_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop57 : b ≤ 57
    · refine ⟨w23Longdev018, 89, 26, 57, by omega, by omega, w23Longdev018_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Longdev019, 89, 58, 89, by omega, by omega, w23Longdev019_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop28 : b ≤ 28
    · refine ⟨w23Longdev020, 89, 1, 28, by omega, by omega, w23Longdev020_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Longdev021, 89, 29, 89, by omega, by omega, w23Longdev021_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop75 : b ≤ 75
    · refine ⟨w23Longdev022, 89, 1, 75, by omega, by omega, w23Longdev022_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Longdev019, 89, 76, 89, by omega, by omega, w23Longdev019_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w23Longdev023, 89, 1, 89, by omega, by omega, w23Longdev023_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w23Longtriad90 : schedule 3350 3439 11 90 140 26670000000000000 ⟨3494013837982849,36664359450858913,333344797135140⟩ 0 1 w23Longdev033 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w23Longdev033_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w23Longdev001, 89, 1, 1, by omega, by omega, w23Longdev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop5 : b ≤ 5
    · refine ⟨w23Longdev001, 89, 2, 5, by omega, by omega, w23Longdev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop10 : b ≤ 10
    · refine ⟨w23Longdev025, 89, 6, 10, by omega, by omega, w23Longdev025_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop26 : b ≤ 26
    · refine ⟨w23Longdev026, 89, 11, 26, by omega, by omega, w23Longdev026_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop70 : b ≤ 70
    · refine ⟨w23Longdev027, 89, 27, 70, by omega, by omega, w23Longdev027_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Longdev028, 89, 71, 140, by omega, by omega, w23Longdev028_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop35 : b ≤ 35
    · refine ⟨w23Longdev029, 89, 1, 35, by omega, by omega, w23Longdev029_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Longdev030, 89, 36, 140, by omega, by omega, w23Longdev030_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop103 : b ≤ 103
    · refine ⟨w23Longdev031, 89, 1, 103, by omega, by omega, w23Longdev031_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Longdev028, 89, 104, 140, by omega, by omega, w23Longdev028_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w23Longdev032, 89, 1, 140, by omega, by omega, w23Longdev032_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w23Longtriad141 : schedule 3350 3439 11 141 235 26670000000000000 ⟨2936523294170720,32485814646259650,279023316828614⟩ 0 1 w23Longdev042 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w23Longdev042_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w23Longdev001, 89, 1, 1, by omega, by omega, w23Longdev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop4 : b ≤ 4
    · refine ⟨w23Longdev001, 89, 2, 4, by omega, by omega, w23Longdev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop9 : b ≤ 9
    · refine ⟨w23Longdev034, 89, 5, 9, by omega, by omega, w23Longdev034_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop25 : b ≤ 25
    · refine ⟨w23Longdev035, 89, 10, 25, by omega, by omega, w23Longdev035_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop77 : b ≤ 77
    · refine ⟨w23Longdev036, 89, 26, 77, by omega, by omega, w23Longdev036_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Longdev037, 89, 78, 235, by omega, by omega, w23Longdev037_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop36 : b ≤ 36
    · refine ⟨w23Longdev038, 89, 1, 36, by omega, by omega, w23Longdev038_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop201 : b ≤ 201
    · refine ⟨w23Longdev039, 89, 37, 201, by omega, by omega, w23Longdev039_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Longdev037, 89, 202, 235, by omega, by omega, w23Longdev037_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop122 : b ≤ 122
    · refine ⟨w23Longdev040, 89, 1, 122, by omega, by omega, w23Longdev040_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Longdev037, 89, 123, 235, by omega, by omega, w23Longdev037_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w23Longdev041, 89, 1, 235, by omega, by omega, w23Longdev041_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w23Longtriad236 : schedule 3350 3439 11 236 355 26670000000000000 ⟨2525793592877866,16536106004714577,326375578050898⟩ 31650580322632806 5 w23Longdev049 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w23Longdev049_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop5 : b ≤ 5
    · refine ⟨w23Longdev002, 89, 1, 5, by omega, by omega, w23Longdev002_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop8 : b ≤ 8
    · refine ⟨w23Longdev043, 89, 6, 8, by omega, by omega, w23Longdev043_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop15 : b ≤ 15
    · refine ⟨w23Longdev044, 89, 9, 15, by omega, by omega, w23Longdev044_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop31 : b ≤ 31
    · refine ⟨w23Longdev045, 89, 16, 31, by omega, by omega, w23Longdev045_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop66 : b ≤ 66
    · refine ⟨w23Longdev046, 89, 32, 66, by omega, by omega, w23Longdev046_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop183 : b ≤ 183
    · refine ⟨w23Longdev047, 89, 67, 183, by omega, by omega, w23Longdev047_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Longdev048, 89, 184, 355, by omega, by omega, w23Longdev048_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop21 : b ≤ 21
    · refine ⟨w23Longdev049, 89, 1, 21, by omega, by omega, w23Longdev049_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop89 : b ≤ 89
    · refine ⟨w23Longdev050, 89, 22, 89, by omega, by omega, w23Longdev050_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Longdev051, 89, 90, 355, by omega, by omega, w23Longdev051_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop66 : b ≤ 66
    · refine ⟨w23Longdev052, 89, 1, 66, by omega, by omega, w23Longdev052_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Longdev053, 89, 67, 355, by omega, by omega, w23Longdev053_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop150 : b ≤ 150
    · refine ⟨w23Longdev054, 89, 1, 150, by omega, by omega, w23Longdev054_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Longdev048, 89, 151, 355, by omega, by omega, w23Longdev048_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w23Longtriad356 : schedule 3350 3439 11 356 490 26670000000000000 ⟨2936523294170720,10000000000000000,300305663350287⟩ 17831090914387076 5 w23Longdev067 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w23Longdev067_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop3 : b ≤ 3
    · refine ⟨w23Longdev001, 89, 1, 3, by omega, by omega, w23Longdev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop5 : b ≤ 5
    · refine ⟨w23Longdev055, 89, 4, 5, by omega, by omega, w23Longdev055_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop6 : b ≤ 6
    · refine ⟨w23Longdev056, 89, 6, 6, by omega, by omega, w23Longdev056_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop8 : b ≤ 8
    · refine ⟨w23Longdev057, 89, 7, 8, by omega, by omega, w23Longdev057_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop11 : b ≤ 11
    · refine ⟨w23Longdev058, 89, 9, 11, by omega, by omega, w23Longdev058_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop16 : b ≤ 16
    · refine ⟨w23Longdev059, 89, 12, 16, by omega, by omega, w23Longdev059_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop24 : b ≤ 24
    · refine ⟨w23Longdev060, 89, 17, 24, by omega, by omega, w23Longdev060_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop33 : b ≤ 33
    · refine ⟨w23Longdev061, 89, 25, 33, by omega, by omega, w23Longdev061_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop52 : b ≤ 52
    · refine ⟨w23Longdev062, 89, 34, 52, by omega, by omega, w23Longdev062_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop74 : b ≤ 74
    · refine ⟨w23Longdev063, 89, 53, 74, by omega, by omega, w23Longdev063_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop108 : b ≤ 108
    · refine ⟨w23Longdev064, 89, 75, 108, by omega, by omega, w23Longdev064_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop242 : b ≤ 242
    · refine ⟨w23Longdev065, 89, 109, 242, by omega, by omega, w23Longdev065_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Longdev066, 89, 243, 490, by omega, by omega, w23Longdev066_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop13 : b ≤ 13
    · refine ⟨w23Longdev067, 89, 1, 13, by omega, by omega, w23Longdev067_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop35 : b ≤ 35
    · refine ⟨w23Longdev068, 89, 14, 35, by omega, by omega, w23Longdev068_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop104 : b ≤ 104
    · refine ⟨w23Longdev069, 89, 36, 104, by omega, by omega, w23Longdev069_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop397 : b ≤ 397
    · refine ⟨w23Longdev065, 89, 105, 397, by omega, by omega, w23Longdev065_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Longdev066, 89, 398, 490, by omega, by omega, w23Longdev066_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop54 : b ≤ 54
    · refine ⟨w23Longdev070, 89, 1, 54, by omega, by omega, w23Longdev070_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop198 : b ≤ 198
    · refine ⟨w23Longdev071, 89, 55, 198, by omega, by omega, w23Longdev071_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Longdev066, 89, 199, 490, by omega, by omega, w23Longdev066_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop95 : b ≤ 95
    · refine ⟨w23Longdev072, 89, 1, 95, by omega, by omega, w23Longdev072_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop486 : b ≤ 486
    · refine ⟨w23Longdev048, 89, 96, 486, by omega, by omega, w23Longdev048_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w23Longdev066, 89, 487, 490, by omega, by omega, w23Longdev066_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

theorem projected3350_triad11_3439_7045 {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179002 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3439)
    (hl : 3350 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3439)
    (hp : Triad p 11 a) (ha : p.degreeOf 3 = a) (hpos : 1 ≤ a) (hmax : a ≤ 490)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 26670000000000000 := by
  by_cases hlast37 : a ≤ 37
  · exact schedule_count_end7045 hlo hhi hl hh w23Longtriad1 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast60 : a ≤ 60
  · exact schedule_count_end7045 hlo hhi hl hh w23Longtriad38 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast89 : a ≤ 89
  · exact schedule_count_end7045 hlo hhi hl hh w23Longtriad61 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast140 : a ≤ 140
  · exact schedule_count_end7045 hlo hhi hl hh w23Longtriad90 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast235 : a ≤ 235
  · exact schedule_count_end7045 hlo hhi hl hh w23Longtriad141 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast355 : a ≤ 355
  · exact schedule_count_end7045 hlo hhi hl hh w23Longtriad236 hp ha hpos (by omega) (by omega) hs hz
  exact schedule_count_end7045 hlo hhi hl hh w23Longtriad356 hp ha hpos (by omega) (by omega) hs hz

#print axioms projected3350_triad11_3439_7045

end Koala7039.Projection

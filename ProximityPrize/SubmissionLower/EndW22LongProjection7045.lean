import ProximityPrize.SubmissionLower.W22LongProjectionDevices7045PartBundle000
import ProximityPrize.SubmissionLower.EndScaledFund7045

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem w22Longtriad1 : schedule 3281 3349 11 1 37 27250000000000000 ⟨3305493084133036,50240403826163654,57379187258019⟩ 0 1 w22Longdev009 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w22Longdev009_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w22Longdev001, 89, 1, 1, by omega, by omega, w22Longdev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop8 : b ≤ 8
    · refine ⟨w22Longdev002, 89, 2, 8, by omega, by omega, w22Longdev002_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop10 : b ≤ 10
    · refine ⟨w22Longdev003, 89, 9, 10, by omega, by omega, w22Longdev003_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop12 : b ≤ 12
    · refine ⟨w22Longdev004, 89, 11, 12, by omega, by omega, w22Longdev004_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop17 : b ≤ 17
    · refine ⟨w22Longdev005, 89, 13, 17, by omega, by omega, w22Longdev005_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop24 : b ≤ 24
    · refine ⟨w22Longdev006, 89, 18, 24, by omega, by omega, w22Longdev006_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop30 : b ≤ 30
    · refine ⟨w22Longdev007, 89, 25, 30, by omega, by omega, w22Longdev007_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22Longdev008, 89, 31, 37, by omega, by omega, w22Longdev008_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop17 : b ≤ 17
    · refine ⟨w22Longdev009, 89, 1, 17, by omega, by omega, w22Longdev009_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22Longdev006, 89, 18, 37, by omega, by omega, w22Longdev006_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w22Longdev010, 89, 1, 37, by omega, by omega, w22Longdev010_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w22Longdev011, 89, 1, 37, by omega, by omega, w22Longdev011_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w22Longtriad38 : schedule 3281 3349 11 38 60 27250000000000000 ⟨3305493084133036,48885506768566362,124579946932580⟩ 0 1 w22Longdev009 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w22Longdev009_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w22Longdev001, 89, 1, 1, by omega, by omega, w22Longdev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop8 : b ≤ 8
    · refine ⟨w22Longdev002, 89, 2, 8, by omega, by omega, w22Longdev002_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop10 : b ≤ 10
    · refine ⟨w22Longdev003, 89, 9, 10, by omega, by omega, w22Longdev003_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop12 : b ≤ 12
    · refine ⟨w22Longdev004, 89, 11, 12, by omega, by omega, w22Longdev004_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop17 : b ≤ 17
    · refine ⟨w22Longdev005, 89, 13, 17, by omega, by omega, w22Longdev005_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop24 : b ≤ 24
    · refine ⟨w22Longdev006, 89, 18, 24, by omega, by omega, w22Longdev006_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop30 : b ≤ 30
    · refine ⟨w22Longdev007, 89, 25, 30, by omega, by omega, w22Longdev007_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop39 : b ≤ 39
    · refine ⟨w22Longdev008, 89, 31, 39, by omega, by omega, w22Longdev008_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop43 : b ≤ 43
    · refine ⟨w22Longdev012, 89, 40, 43, by omega, by omega, w22Longdev012_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop49 : b ≤ 49
    · refine ⟨w22Longdev013, 89, 44, 49, by omega, by omega, w22Longdev013_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop56 : b ≤ 56
    · refine ⟨w22Longdev014, 89, 50, 56, by omega, by omega, w22Longdev014_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22Longdev015, 89, 57, 60, by omega, by omega, w22Longdev015_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop16 : b ≤ 16
    · refine ⟨w22Longdev009, 89, 1, 16, by omega, by omega, w22Longdev009_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop46 : b ≤ 46
    · refine ⟨w22Longdev016, 89, 17, 46, by omega, by omega, w22Longdev016_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22Longdev017, 89, 47, 60, by omega, by omega, w22Longdev017_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w22Longdev018, 89, 1, 60, by omega, by omega, w22Longdev018_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w22Longdev011, 89, 1, 60, by omega, by omega, w22Longdev011_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w22Longtriad61 : schedule 3281 3349 11 61 89 27250000000000000 ⟨3305493084133036,43470781110293104,315730713510865⟩ 0 1 w22Longdev027 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w22Longdev027_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w22Longdev001, 89, 1, 1, by omega, by omega, w22Longdev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop7 : b ≤ 7
    · refine ⟨w22Longdev002, 89, 2, 7, by omega, by omega, w22Longdev002_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop13 : b ≤ 13
    · refine ⟨w22Longdev019, 89, 8, 13, by omega, by omega, w22Longdev019_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop29 : b ≤ 29
    · refine ⟨w22Longdev020, 89, 14, 29, by omega, by omega, w22Longdev020_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop69 : b ≤ 69
    · refine ⟨w22Longdev021, 89, 30, 69, by omega, by omega, w22Longdev021_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22Longdev022, 89, 70, 89, by omega, by omega, w22Longdev022_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop28 : b ≤ 28
    · refine ⟨w22Longdev023, 89, 1, 28, by omega, by omega, w22Longdev023_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22Longdev024, 89, 29, 89, by omega, by omega, w22Longdev024_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop74 : b ≤ 74
    · refine ⟨w22Longdev025, 89, 1, 74, by omega, by omega, w22Longdev025_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22Longdev022, 89, 75, 89, by omega, by omega, w22Longdev022_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w22Longdev026, 89, 1, 89, by omega, by omega, w22Longdev026_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w22Longtriad90 : schedule 3281 3349 11 90 140 27250000000000000 ⟨3399689609828504,39277698640982363,314255168783336⟩ 0 1 w22Longdev036 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w22Longdev036_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w22Longdev001, 89, 1, 1, by omega, by omega, w22Longdev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop5 : b ≤ 5
    · refine ⟨w22Longdev001, 89, 2, 5, by omega, by omega, w22Longdev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop11 : b ≤ 11
    · refine ⟨w22Longdev028, 89, 6, 11, by omega, by omega, w22Longdev028_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop27 : b ≤ 27
    · refine ⟨w22Longdev029, 89, 12, 27, by omega, by omega, w22Longdev029_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop72 : b ≤ 72
    · refine ⟨w22Longdev030, 89, 28, 72, by omega, by omega, w22Longdev030_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22Longdev031, 89, 73, 140, by omega, by omega, w22Longdev031_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop36 : b ≤ 36
    · refine ⟨w22Longdev032, 89, 1, 36, by omega, by omega, w22Longdev032_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22Longdev033, 89, 37, 140, by omega, by omega, w22Longdev033_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop106 : b ≤ 106
    · refine ⟨w22Longdev034, 89, 1, 106, by omega, by omega, w22Longdev034_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22Longdev031, 89, 107, 140, by omega, by omega, w22Longdev031_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w22Longdev035, 89, 1, 140, by omega, by omega, w22Longdev035_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w22Longtriad141 : schedule 3281 3349 11 141 235 27250000000000000 ⟨3445927188312380,33088258580193261,288436147764519⟩ 0 1 w22Longdev046 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w22Longdev046_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨w22Longdev037, 89, 1, 1, by omega, by omega, w22Longdev037_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop4 : b ≤ 4
    · refine ⟨w22Longdev002, 89, 2, 4, by omega, by omega, w22Longdev002_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop9 : b ≤ 9
    · refine ⟨w22Longdev038, 89, 5, 9, by omega, by omega, w22Longdev038_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop25 : b ≤ 25
    · refine ⟨w22Longdev039, 89, 10, 25, by omega, by omega, w22Longdev039_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop61 : b ≤ 61
    · refine ⟨w22Longdev040, 89, 26, 61, by omega, by omega, w22Longdev040_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop115 : b ≤ 115
    · refine ⟨w22Longdev031, 89, 62, 115, by omega, by omega, w22Longdev031_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22Longdev041, 89, 116, 235, by omega, by omega, w22Longdev041_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop37 : b ≤ 37
    · refine ⟨w22Longdev042, 89, 1, 37, by omega, by omega, w22Longdev042_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop185 : b ≤ 185
    · refine ⟨w22Longdev043, 89, 38, 185, by omega, by omega, w22Longdev043_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22Longdev041, 89, 186, 235, by omega, by omega, w22Longdev041_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop120 : b ≤ 120
    · refine ⟨w22Longdev044, 89, 1, 120, by omega, by omega, w22Longdev044_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22Longdev041, 89, 121, 235, by omega, by omega, w22Longdev041_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨w22Longdev045, 89, 1, 235, by omega, by omega, w22Longdev045_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w22Longtriad236 : schedule 3281 3349 11 236 355 27250000000000000 ⟨3332751574426075,15951284573001427,323767245272693⟩ 23769706573235772 5 w22Longdev054 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w22Longdev054_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop5 : b ≤ 5
    · refine ⟨w22Longdev002, 89, 1, 5, by omega, by omega, w22Longdev002_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop7 : b ≤ 7
    · refine ⟨w22Longdev047, 89, 6, 7, by omega, by omega, w22Longdev047_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop12 : b ≤ 12
    · refine ⟨w22Longdev048, 89, 8, 12, by omega, by omega, w22Longdev048_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop22 : b ≤ 22
    · refine ⟨w22Longdev049, 89, 13, 22, by omega, by omega, w22Longdev049_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop45 : b ≤ 45
    · refine ⟨w22Longdev050, 89, 23, 45, by omega, by omega, w22Longdev050_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop95 : b ≤ 95
    · refine ⟨w22Longdev051, 89, 46, 95, by omega, by omega, w22Longdev051_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop187 : b ≤ 187
    · refine ⟨w22Longdev052, 89, 96, 187, by omega, by omega, w22Longdev052_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22Longdev053, 89, 188, 355, by omega, by omega, w22Longdev053_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop21 : b ≤ 21
    · refine ⟨w22Longdev054, 89, 1, 21, by omega, by omega, w22Longdev054_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop87 : b ≤ 87
    · refine ⟨w22Longdev050, 89, 22, 87, by omega, by omega, w22Longdev050_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop333 : b ≤ 333
    · refine ⟨w22Longdev052, 89, 88, 333, by omega, by omega, w22Longdev052_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22Longdev053, 89, 334, 355, by omega, by omega, w22Longdev053_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop59 : b ≤ 59
    · refine ⟨w22Longdev055, 89, 1, 59, by omega, by omega, w22Longdev055_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop347 : b ≤ 347
    · refine ⟨w22Longdev056, 89, 60, 347, by omega, by omega, w22Longdev056_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22Longdev053, 89, 348, 355, by omega, by omega, w22Longdev053_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop147 : b ≤ 147
    · refine ⟨w22Longdev057, 89, 1, 147, by omega, by omega, w22Longdev057_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22Longdev053, 89, 148, 355, by omega, by omega, w22Longdev053_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem w22Longtriad356 : schedule 3281 3349 11 356 490 27250000000000000 ⟨3103385652402677,10345367300327023,301312568189767⟩ 18304273685244924 5 w22Longdev070 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w22Longdev070_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop3 : b ≤ 3
    · refine ⟨w22Longdev001, 89, 1, 3, by omega, by omega, w22Longdev001_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop5 : b ≤ 5
    · refine ⟨w22Longdev058, 89, 4, 5, by omega, by omega, w22Longdev058_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop6 : b ≤ 6
    · refine ⟨w22Longdev059, 89, 6, 6, by omega, by omega, w22Longdev059_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop7 : b ≤ 7
    · refine ⟨w22Longdev060, 89, 7, 7, by omega, by omega, w22Longdev060_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop9 : b ≤ 9
    · refine ⟨w22Longdev061, 89, 8, 9, by omega, by omega, w22Longdev061_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop13 : b ≤ 13
    · refine ⟨w22Longdev062, 89, 10, 13, by omega, by omega, w22Longdev062_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop18 : b ≤ 18
    · refine ⟨w22Longdev063, 89, 14, 18, by omega, by omega, w22Longdev063_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop25 : b ≤ 25
    · refine ⟨w22Longdev064, 89, 19, 25, by omega, by omega, w22Longdev064_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop35 : b ≤ 35
    · refine ⟨w22Longdev065, 89, 26, 35, by omega, by omega, w22Longdev065_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop55 : b ≤ 55
    · refine ⟨w22Longdev066, 89, 36, 55, by omega, by omega, w22Longdev066_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop80 : b ≤ 80
    · refine ⟨w22Longdev067, 89, 56, 80, by omega, by omega, w22Longdev067_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop113 : b ≤ 113
    · refine ⟨w22Longdev068, 89, 81, 113, by omega, by omega, w22Longdev068_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop193 : b ≤ 193
    · refine ⟨w22Longdev053, 89, 114, 193, by omega, by omega, w22Longdev053_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22Longdev069, 89, 194, 490, by omega, by omega, w22Longdev069_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop13 : b ≤ 13
    · refine ⟨w22Longdev070, 89, 1, 13, by omega, by omega, w22Longdev070_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop36 : b ≤ 36
    · refine ⟨w22Longdev063, 89, 14, 36, by omega, by omega, w22Longdev063_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop104 : b ≤ 104
    · refine ⟨w22Longdev066, 89, 37, 104, by omega, by omega, w22Longdev066_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop204 : b ≤ 204
    · refine ⟨w22Longdev068, 89, 105, 204, by omega, by omega, w22Longdev068_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22Longdev069, 89, 205, 490, by omega, by omega, w22Longdev069_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop54 : b ≤ 54
    · refine ⟨w22Longdev071, 89, 1, 54, by omega, by omega, w22Longdev071_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop208 : b ≤ 208
    · refine ⟨w22Longdev067, 89, 55, 208, by omega, by omega, w22Longdev067_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22Longdev069, 89, 209, 490, by omega, by omega, w22Longdev069_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop95 : b ≤ 95
    · refine ⟨w22Longdev072, 89, 1, 95, by omega, by omega, w22Longdev072_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop343 : b ≤ 343
    · refine ⟨w22Longdev068, 89, 96, 343, by omega, by omega, w22Longdev068_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨w22Longdev069, 89, 344, 490, by omega, by omega, w22Longdev069_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

theorem projected3281_triad11_3349_7045 {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179002 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3439)
    (hl : 3281 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3349)
    (hp : Triad p 11 a) (ha : p.degreeOf 3 = a) (hpos : 1 ≤ a) (hmax : a ≤ 490)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 27250000000000000 := by
  by_cases hlast37 : a ≤ 37
  · exact schedule_count_end7045 hlo hhi hl hh w22Longtriad1 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast60 : a ≤ 60
  · exact schedule_count_end7045 hlo hhi hl hh w22Longtriad38 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast89 : a ≤ 89
  · exact schedule_count_end7045 hlo hhi hl hh w22Longtriad61 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast140 : a ≤ 140
  · exact schedule_count_end7045 hlo hhi hl hh w22Longtriad90 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast235 : a ≤ 235
  · exact schedule_count_end7045 hlo hhi hl hh w22Longtriad141 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast355 : a ≤ 355
  · exact schedule_count_end7045 hlo hhi hl hh w22Longtriad236 hp ha hpos (by omega) (by omega) hs hz
  exact schedule_count_end7045 hlo hhi hl hh w22Longtriad356 hp ha hpos (by omega) (by omega) hs hz

#print axioms projected3281_triad11_3349_7045

end Koala7039.Projection

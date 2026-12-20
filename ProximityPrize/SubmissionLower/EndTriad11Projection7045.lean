import ProximityPrize.SubmissionLower.EndProjectionDevices7045PartBundle000
import ProximityPrize.SubmissionLower.EndScaledFund7045

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem endProjtriad1 : schedule 3201 3439 11 1 37 29800000000000000 ⟨3585314498566060,55370889769293548,10000000000000⟩ 0 1 endProjdev029 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, endProjdev029_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨endProjdev017, 89, 1, 1, by omega, by omega, endProjdev017_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop9 : b ≤ 9
    · refine ⟨endProjdev026, 89, 2, 9, by omega, by omega, endProjdev026_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop10 : b ≤ 10
    · refine ⟨endProjdev020, 89, 10, 10, by omega, by omega, endProjdev020_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop11 : b ≤ 11
    · refine ⟨endProjdev021, 89, 11, 11, by omega, by omega, endProjdev021_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop13 : b ≤ 13
    · refine ⟨endProjdev090, 89, 12, 13, by omega, by omega, endProjdev090_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop16 : b ≤ 16
    · refine ⟨endProjdev091, 89, 14, 16, by omega, by omega, endProjdev091_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop20 : b ≤ 20
    · refine ⟨endProjdev023, 89, 17, 20, by omega, by omega, endProjdev023_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop27 : b ≤ 27
    · refine ⟨endProjdev092, 89, 21, 27, by omega, by omega, endProjdev092_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop35 : b ≤ 35
    · refine ⟨endProjdev093, 89, 28, 35, by omega, by omega, endProjdev093_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev030, 89, 36, 37, by omega, by omega, endProjdev030_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop17 : b ≤ 17
    · refine ⟨endProjdev026, 89, 1, 17, by omega, by omega, endProjdev026_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev094, 89, 18, 37, by omega, by omega, endProjdev094_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨endProjdev036, 89, 1, 37, by omega, by omega, endProjdev036_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨endProjdev028, 89, 1, 37, by omega, by omega, endProjdev028_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem endProjtriad38 : schedule 3201 3439 11 38 60 29800000000000000 ⟨3585314498566060,55177508452786528,31486812945227⟩ 0 1 endProjdev029 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, endProjdev029_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨endProjdev017, 89, 1, 1, by omega, by omega, endProjdev017_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop9 : b ≤ 9
    · refine ⟨endProjdev026, 89, 2, 9, by omega, by omega, endProjdev026_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop10 : b ≤ 10
    · refine ⟨endProjdev020, 89, 10, 10, by omega, by omega, endProjdev020_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop11 : b ≤ 11
    · refine ⟨endProjdev021, 89, 11, 11, by omega, by omega, endProjdev021_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop13 : b ≤ 13
    · refine ⟨endProjdev090, 89, 12, 13, by omega, by omega, endProjdev090_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop16 : b ≤ 16
    · refine ⟨endProjdev091, 89, 14, 16, by omega, by omega, endProjdev091_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop20 : b ≤ 20
    · refine ⟨endProjdev023, 89, 17, 20, by omega, by omega, endProjdev023_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop27 : b ≤ 27
    · refine ⟨endProjdev092, 89, 21, 27, by omega, by omega, endProjdev092_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop36 : b ≤ 36
    · refine ⟨endProjdev093, 89, 28, 36, by omega, by omega, endProjdev093_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop44 : b ≤ 44
    · refine ⟨endProjdev030, 89, 37, 44, by omega, by omega, endProjdev030_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop50 : b ≤ 50
    · refine ⟨endProjdev031, 89, 45, 50, by omega, by omega, endProjdev031_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop52 : b ≤ 52
    · refine ⟨endProjdev032, 89, 51, 52, by omega, by omega, endProjdev032_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop54 : b ≤ 54
    · refine ⟨endProjdev095, 89, 53, 54, by omega, by omega, endProjdev095_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop58 : b ≤ 58
    · refine ⟨endProjdev033, 89, 55, 58, by omega, by omega, endProjdev033_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev034, 89, 59, 60, by omega, by omega, endProjdev034_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop17 : b ≤ 17
    · refine ⟨endProjdev026, 89, 1, 17, by omega, by omega, endProjdev026_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop46 : b ≤ 46
    · refine ⟨endProjdev096, 89, 18, 46, by omega, by omega, endProjdev096_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev097, 89, 47, 60, by omega, by omega, endProjdev097_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨endProjdev036, 89, 1, 60, by omega, by omega, endProjdev036_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨endProjdev028, 89, 1, 60, by omega, by omega, endProjdev028_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem endProjtriad61 : schedule 3201 3439 11 61 89 29800000000000000 ⟨3591004428129372,49616178430289077,271058351551932⟩ 0 1 endProjdev044 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, endProjdev044_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨endProjdev045, 89, 1, 1, by omega, by omega, endProjdev045_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop8 : b ≤ 8
    · refine ⟨endProjdev026, 89, 2, 8, by omega, by omega, endProjdev026_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop15 : b ≤ 15
    · refine ⟨endProjdev098, 89, 9, 15, by omega, by omega, endProjdev098_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop32 : b ≤ 32
    · refine ⟨endProjdev038, 89, 16, 32, by omega, by omega, endProjdev038_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop73 : b ≤ 73
    · refine ⟨endProjdev041, 89, 33, 73, by omega, by omega, endProjdev041_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev099, 89, 74, 89, by omega, by omega, endProjdev099_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop31 : b ≤ 31
    · refine ⟨endProjdev040, 89, 1, 31, by omega, by omega, endProjdev040_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev041, 89, 32, 89, by omega, by omega, endProjdev041_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop81 : b ≤ 81
    · refine ⟨endProjdev042, 89, 1, 81, by omega, by omega, endProjdev042_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev099, 89, 82, 89, by omega, by omega, endProjdev099_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨endProjdev043, 89, 1, 89, by omega, by omega, endProjdev043_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem endProjtriad90 : schedule 3201 3439 11 90 140 29800000000000000 ⟨4033517659809835,42559139514736988,307568364893147⟩ 0 1 endProjdev053 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, endProjdev053_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨endProjdev045, 89, 1, 1, by omega, by omega, endProjdev045_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop6 : b ≤ 6
    · refine ⟨endProjdev026, 89, 2, 6, by omega, by omega, endProjdev026_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop13 : b ≤ 13
    · refine ⟨endProjdev046, 89, 7, 13, by omega, by omega, endProjdev046_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop30 : b ≤ 30
    · refine ⟨endProjdev100, 89, 14, 30, by omega, by omega, endProjdev100_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop77 : b ≤ 77
    · refine ⟨endProjdev101, 89, 31, 77, by omega, by omega, endProjdev101_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev049, 89, 78, 140, by omega, by omega, endProjdev049_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop39 : b ≤ 39
    · refine ⟨endProjdev050, 89, 1, 39, by omega, by omega, endProjdev050_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev048, 89, 40, 140, by omega, by omega, endProjdev048_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop112 : b ≤ 112
    · refine ⟨endProjdev051, 89, 1, 112, by omega, by omega, endProjdev051_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev049, 89, 113, 140, by omega, by omega, endProjdev049_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨endProjdev052, 89, 1, 140, by omega, by omega, endProjdev052_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem endProjtriad141 : schedule 3201 3439 11 141 235 29800000000000000 ⟨3072750489292060,40133384828094110,310377448563767⟩ 0 1 endProjdev063 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, endProjdev063_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨endProjdev045, 89, 1, 1, by omega, by omega, endProjdev045_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop4 : b ≤ 4
    · refine ⟨endProjdev045, 89, 2, 4, by omega, by omega, endProjdev045_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop10 : b ≤ 10
    · refine ⟨endProjdev054, 89, 5, 10, by omega, by omega, endProjdev054_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop31 : b ≤ 31
    · refine ⟨endProjdev055, 89, 11, 31, by omega, by omega, endProjdev055_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop103 : b ≤ 103
    · refine ⟨endProjdev056, 89, 32, 103, by omega, by omega, endProjdev056_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev057, 89, 104, 235, by omega, by omega, endProjdev057_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop45 : b ≤ 45
    · refine ⟨endProjdev058, 89, 1, 45, by omega, by omega, endProjdev058_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev059, 89, 46, 235, by omega, by omega, endProjdev059_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop133 : b ≤ 133
    · refine ⟨endProjdev060, 89, 1, 133, by omega, by omega, endProjdev060_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev061, 89, 134, 235, by omega, by omega, endProjdev061_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨endProjdev062, 89, 1, 235, by omega, by omega, endProjdev062_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem endProjtriad236 : schedule 3201 3439 11 236 355 29800000000000000 ⟨2844095529251396,23413914048131124,348135505040638⟩ 21030233403764684 5 endProjdev070 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, endProjdev070_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop4 : b ≤ 4
    · refine ⟨endProjdev045, 89, 1, 4, by omega, by omega, endProjdev045_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop5 : b ≤ 5
    · refine ⟨endProjdev065, 89, 5, 5, by omega, by omega, endProjdev065_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop10 : b ≤ 10
    · refine ⟨endProjdev102, 89, 6, 10, by omega, by omega, endProjdev102_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop21 : b ≤ 21
    · refine ⟨endProjdev066, 89, 11, 21, by omega, by omega, endProjdev066_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop46 : b ≤ 46
    · refine ⟨endProjdev103, 89, 22, 46, by omega, by omega, endProjdev103_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop137 : b ≤ 137
    · refine ⟨endProjdev071, 89, 47, 137, by omega, by omega, endProjdev071_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop320 : b ≤ 320
    · refine ⟨endProjdev061, 89, 138, 320, by omega, by omega, endProjdev061_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev069, 89, 321, 355, by omega, by omega, endProjdev069_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop31 : b ≤ 31
    · refine ⟨endProjdev070, 89, 1, 31, by omega, by omega, endProjdev070_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop156 : b ≤ 156
    · refine ⟨endProjdev067, 89, 32, 156, by omega, by omega, endProjdev067_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev069, 89, 157, 355, by omega, by omega, endProjdev069_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop77 : b ≤ 77
    · refine ⟨endProjdev072, 89, 1, 77, by omega, by omega, endProjdev072_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev068, 89, 78, 355, by omega, by omega, endProjdev068_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop216 : b ≤ 216
    · refine ⟨endProjdev073, 89, 1, 216, by omega, by omega, endProjdev073_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev069, 89, 217, 355, by omega, by omega, endProjdev069_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem endProjtriad356 : schedule 3201 3439 11 356 490 29800000000000000 ⟨2844447107245518,12175404779010534,335125907614253⟩ 25353296900812928 5 endProjdev083 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, endProjdev083_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop3 : b ≤ 3
    · refine ⟨endProjdev045, 89, 1, 3, by omega, by omega, endProjdev045_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop4 : b ≤ 4
    · refine ⟨endProjdev064, 90, 4, 4, by omega, by omega, endProjdev064_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop5 : b ≤ 5
    · refine ⟨endProjdev075, 89, 5, 5, by omega, by omega, endProjdev075_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop6 : b ≤ 6
    · refine ⟨endProjdev076, 89, 6, 6, by omega, by omega, endProjdev076_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop8 : b ≤ 8
    · refine ⟨endProjdev104, 89, 7, 8, by omega, by omega, endProjdev104_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop12 : b ≤ 12
    · refine ⟨endProjdev077, 89, 9, 12, by omega, by omega, endProjdev077_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop19 : b ≤ 19
    · refine ⟨endProjdev105, 89, 13, 19, by omega, by omega, endProjdev105_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop31 : b ≤ 31
    · refine ⟨endProjdev084, 89, 20, 31, by omega, by omega, endProjdev084_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop48 : b ≤ 48
    · refine ⟨endProjdev106, 89, 32, 48, by omega, by omega, endProjdev106_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop76 : b ≤ 76
    · refine ⟨endProjdev080, 89, 49, 76, by omega, by omega, endProjdev080_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop108 : b ≤ 108
    · refine ⟨endProjdev085, 89, 77, 108, by omega, by omega, endProjdev085_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop184 : b ≤ 184
    · refine ⟨endProjdev107, 89, 109, 184, by omega, by omega, endProjdev107_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop480 : b ≤ 480
    · refine ⟨endProjdev069, 89, 185, 480, by omega, by omega, endProjdev069_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev082, 89, 481, 490, by omega, by omega, endProjdev082_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop15 : b ≤ 15
    · refine ⟨endProjdev083, 89, 1, 15, by omega, by omega, endProjdev083_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop47 : b ≤ 47
    · refine ⟨endProjdev108, 89, 16, 47, by omega, by omega, endProjdev108_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop142 : b ≤ 142
    · refine ⟨endProjdev080, 89, 48, 142, by omega, by omega, endProjdev080_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev069, 89, 143, 490, by omega, by omega, endProjdev069_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop63 : b ≤ 63
    · refine ⟨endProjdev086, 89, 1, 63, by omega, by omega, endProjdev086_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop274 : b ≤ 274
    · refine ⟨endProjdev085, 89, 64, 274, by omega, by omega, endProjdev085_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev069, 89, 275, 490, by omega, by omega, endProjdev069_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop111 : b ≤ 111
    · refine ⟨endProjdev087, 89, 1, 111, by omega, by omega, endProjdev087_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev107, 89, 112, 490, by omega, by omega, endProjdev107_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

theorem projected3201_triad11_3439_7045 {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179002 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3439)
    (hl : 3201 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3439)
    (hp : Triad p 11 a) (ha : p.degreeOf 3 = a) (hpos : 1 ≤ a) (hmax : a ≤ 490)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 29800000000000000 := by
  by_cases hlast37 : a ≤ 37
  · exact schedule_count_end7045 hlo hhi hl hh endProjtriad1 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast60 : a ≤ 60
  · exact schedule_count_end7045 hlo hhi hl hh endProjtriad38 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast89 : a ≤ 89
  · exact schedule_count_end7045 hlo hhi hl hh endProjtriad61 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast140 : a ≤ 140
  · exact schedule_count_end7045 hlo hhi hl hh endProjtriad90 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast235 : a ≤ 235
  · exact schedule_count_end7045 hlo hhi hl hh endProjtriad141 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast355 : a ≤ 355
  · exact schedule_count_end7045 hlo hhi hl hh endProjtriad236 hp ha hpos (by omega) (by omega) hs hz
  exact schedule_count_end7045 hlo hhi hl hh endProjtriad356 hp ha hpos (by omega) (by omega) hs hz

#print axioms projected3201_triad11_3439_7045

end Koala7039.Projection

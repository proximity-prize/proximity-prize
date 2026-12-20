import ProximityPrize.SubmissionLower.EndProjectionDevices7045PartBundle000
import ProximityPrize.SubmissionLower.EndScaledFund7045

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem endProjtriad1 : schedule 3201 3439 8 1 37 23750000000000000 ⟨3024797197873136,47763303970964501,10000000000000⟩ 0 1 endProjdev029 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, endProjdev029_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨endProjdev017, 89, 1, 1, by omega, by omega, endProjdev017_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop8 : b ≤ 8
    · refine ⟨endProjdev018, 89, 2, 8, by omega, by omega, endProjdev018_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop9 : b ≤ 9
    · refine ⟨endProjdev019, 89, 9, 9, by omega, by omega, endProjdev019_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop10 : b ≤ 10
    · refine ⟨endProjdev020, 89, 10, 10, by omega, by omega, endProjdev020_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop12 : b ≤ 12
    · refine ⟨endProjdev021, 89, 11, 12, by omega, by omega, endProjdev021_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop16 : b ≤ 16
    · refine ⟨endProjdev022, 89, 13, 16, by omega, by omega, endProjdev022_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop21 : b ≤ 21
    · refine ⟨endProjdev023, 89, 17, 21, by omega, by omega, endProjdev023_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop30 : b ≤ 30
    · refine ⟨endProjdev024, 89, 22, 30, by omega, by omega, endProjdev024_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev025, 89, 31, 37, by omega, by omega, endProjdev025_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop16 : b ≤ 16
    · refine ⟨endProjdev026, 89, 1, 16, by omega, by omega, endProjdev026_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev023, 89, 17, 37, by omega, by omega, endProjdev023_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨endProjdev027, 89, 1, 37, by omega, by omega, endProjdev027_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨endProjdev028, 89, 1, 37, by omega, by omega, endProjdev028_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem endProjtriad38 : schedule 3201 3439 8 38 60 23750000000000000 ⟨3024797197873136,47763303970964501,10000000000000⟩ 0 1 endProjdev029 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, endProjdev029_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨endProjdev017, 89, 1, 1, by omega, by omega, endProjdev017_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop8 : b ≤ 8
    · refine ⟨endProjdev018, 89, 2, 8, by omega, by omega, endProjdev018_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop9 : b ≤ 9
    · refine ⟨endProjdev019, 89, 9, 9, by omega, by omega, endProjdev019_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop10 : b ≤ 10
    · refine ⟨endProjdev020, 89, 10, 10, by omega, by omega, endProjdev020_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop12 : b ≤ 12
    · refine ⟨endProjdev021, 89, 11, 12, by omega, by omega, endProjdev021_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop16 : b ≤ 16
    · refine ⟨endProjdev022, 89, 13, 16, by omega, by omega, endProjdev022_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop21 : b ≤ 21
    · refine ⟨endProjdev023, 89, 17, 21, by omega, by omega, endProjdev023_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop30 : b ≤ 30
    · refine ⟨endProjdev024, 89, 22, 30, by omega, by omega, endProjdev024_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop39 : b ≤ 39
    · refine ⟨endProjdev025, 89, 31, 39, by omega, by omega, endProjdev025_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop45 : b ≤ 45
    · refine ⟨endProjdev030, 89, 40, 45, by omega, by omega, endProjdev030_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop51 : b ≤ 51
    · refine ⟨endProjdev031, 89, 46, 51, by omega, by omega, endProjdev031_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop54 : b ≤ 54
    · refine ⟨endProjdev032, 89, 52, 54, by omega, by omega, endProjdev032_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop58 : b ≤ 58
    · refine ⟨endProjdev033, 89, 55, 58, by omega, by omega, endProjdev033_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev034, 89, 59, 60, by omega, by omega, endProjdev034_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop16 : b ≤ 16
    · refine ⟨endProjdev026, 89, 1, 16, by omega, by omega, endProjdev026_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop43 : b ≤ 43
    · refine ⟨endProjdev023, 89, 17, 43, by omega, by omega, endProjdev023_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev035, 89, 44, 60, by omega, by omega, endProjdev035_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨endProjdev036, 89, 1, 60, by omega, by omega, endProjdev036_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨endProjdev028, 89, 1, 60, by omega, by omega, endProjdev028_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem endProjtriad61 : schedule 3201 3439 8 61 89 23750000000000000 ⟨3240617716288480,40052512090344375,322254897688656⟩ 0 1 endProjdev044 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, endProjdev044_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨endProjdev017, 89, 1, 1, by omega, by omega, endProjdev017_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop7 : b ≤ 7
    · refine ⟨endProjdev018, 89, 2, 7, by omega, by omega, endProjdev018_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop15 : b ≤ 15
    · refine ⟨endProjdev037, 89, 8, 15, by omega, by omega, endProjdev037_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop36 : b ≤ 36
    · refine ⟨endProjdev038, 89, 16, 36, by omega, by omega, endProjdev038_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev039, 89, 37, 89, by omega, by omega, endProjdev039_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop32 : b ≤ 32
    · refine ⟨endProjdev040, 89, 1, 32, by omega, by omega, endProjdev040_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev041, 89, 33, 89, by omega, by omega, endProjdev041_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨endProjdev042, 89, 1, 89, by omega, by omega, endProjdev042_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨endProjdev043, 89, 1, 89, by omega, by omega, endProjdev043_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem endProjtriad90 : schedule 3201 3439 8 90 140 23750000000000000 ⟨3240617716288480,36968656835076172,292972192252594⟩ 0 1 endProjdev053 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, endProjdev053_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨endProjdev045, 89, 1, 1, by omega, by omega, endProjdev045_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop6 : b ≤ 6
    · refine ⟨endProjdev018, 89, 2, 6, by omega, by omega, endProjdev018_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop14 : b ≤ 14
    · refine ⟨endProjdev046, 89, 7, 14, by omega, by omega, endProjdev046_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop44 : b ≤ 44
    · refine ⟨endProjdev047, 89, 15, 44, by omega, by omega, endProjdev047_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop106 : b ≤ 106
    · refine ⟨endProjdev048, 89, 45, 106, by omega, by omega, endProjdev048_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev049, 89, 107, 140, by omega, by omega, endProjdev049_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop43 : b ≤ 43
    · refine ⟨endProjdev050, 89, 1, 43, by omega, by omega, endProjdev050_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev048, 89, 44, 140, by omega, by omega, endProjdev048_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop127 : b ≤ 127
    · refine ⟨endProjdev051, 89, 1, 127, by omega, by omega, endProjdev051_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev049, 89, 128, 140, by omega, by omega, endProjdev049_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨endProjdev052, 89, 1, 140, by omega, by omega, endProjdev052_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem endProjtriad141 : schedule 3201 3439 8 141 235 23750000000000000 ⟨3152607043395564,31900216827134723,266425646980947⟩ 0 1 endProjdev063 89 := by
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
    by_cases stop106 : b ≤ 106
    · refine ⟨endProjdev056, 89, 32, 106, by omega, by omega, endProjdev056_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev057, 89, 107, 235, by omega, by omega, endProjdev057_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop45 : b ≤ 45
    · refine ⟨endProjdev058, 89, 1, 45, by omega, by omega, endProjdev058_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev059, 89, 46, 235, by omega, by omega, endProjdev059_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop135 : b ≤ 135
    · refine ⟨endProjdev060, 89, 1, 135, by omega, by omega, endProjdev060_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev061, 89, 136, 235, by omega, by omega, endProjdev061_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · refine ⟨endProjdev062, 89, 1, 235, by omega, by omega, endProjdev062_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem endProjtriad236 : schedule 3201 3439 8 236 355 23750000000000000 ⟨2879828309406184,28415606631874143,219504686022319⟩ 0 1 endProjdev074 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, endProjdev074_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop1 : b ≤ 1
    · refine ⟨endProjdev045, 89, 1, 1, by omega, by omega, endProjdev045_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop3 : b ≤ 3
    · refine ⟨endProjdev045, 89, 2, 3, by omega, by omega, endProjdev045_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop4 : b ≤ 4
    · refine ⟨endProjdev064, 89, 4, 4, by omega, by omega, endProjdev064_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop10 : b ≤ 10
    · refine ⟨endProjdev065, 89, 5, 10, by omega, by omega, endProjdev065_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop30 : b ≤ 30
    · refine ⟨endProjdev066, 89, 11, 30, by omega, by omega, endProjdev066_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop97 : b ≤ 97
    · refine ⟨endProjdev067, 89, 31, 97, by omega, by omega, endProjdev067_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop186 : b ≤ 186
    · refine ⟨endProjdev068, 89, 98, 186, by omega, by omega, endProjdev068_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev069, 89, 187, 355, by omega, by omega, endProjdev069_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop46 : b ≤ 46
    · refine ⟨endProjdev070, 89, 1, 46, by omega, by omega, endProjdev070_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop263 : b ≤ 263
    · refine ⟨endProjdev071, 89, 47, 263, by omega, by omega, endProjdev071_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev069, 89, 264, 355, by omega, by omega, endProjdev069_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop124 : b ≤ 124
    · refine ⟨endProjdev072, 89, 1, 124, by omega, by omega, endProjdev072_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev061, 89, 125, 355, by omega, by omega, endProjdev061_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop278 : b ≤ 278
    · refine ⟨endProjdev073, 89, 1, 278, by omega, by omega, endProjdev073_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev069, 89, 279, 355, by omega, by omega, endProjdev069_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

private theorem endProjtriad356 : schedule 3201 3439 8 356 490 23750000000000000 ⟨3038370251934328,11197060535976027,264321631073708⟩ 17618604850959134 4 endProjdev083 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, endProjdev083_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hh b hb hbmax
  interval_cases r
  · by_cases stop3 : b ≤ 3
    · refine ⟨endProjdev045, 89, 1, 3, by omega, by omega, endProjdev045_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop4 : b ≤ 4
    · refine ⟨endProjdev064, 89, 4, 4, by omega, by omega, endProjdev064_ok, by decide +kernel, ?_⟩
      rw [ite_eq_left (by omega)]; decide +kernel
    by_cases stop5 : b ≤ 5
    · refine ⟨endProjdev075, 89, 5, 5, by omega, by omega, endProjdev075_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop8 : b ≤ 8
    · refine ⟨endProjdev076, 89, 6, 8, by omega, by omega, endProjdev076_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop14 : b ≤ 14
    · refine ⟨endProjdev077, 89, 9, 14, by omega, by omega, endProjdev077_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop26 : b ≤ 26
    · refine ⟨endProjdev078, 89, 15, 26, by omega, by omega, endProjdev078_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop46 : b ≤ 46
    · refine ⟨endProjdev079, 89, 27, 46, by omega, by omega, endProjdev079_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop83 : b ≤ 83
    · refine ⟨endProjdev080, 89, 47, 83, by omega, by omega, endProjdev080_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop164 : b ≤ 164
    · refine ⟨endProjdev081, 89, 84, 164, by omega, by omega, endProjdev081_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop324 : b ≤ 324
    · refine ⟨endProjdev069, 89, 165, 324, by omega, by omega, endProjdev069_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev082, 89, 325, 490, by omega, by omega, endProjdev082_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop19 : b ≤ 19
    · refine ⟨endProjdev083, 89, 1, 19, by omega, by omega, endProjdev083_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop68 : b ≤ 68
    · refine ⟨endProjdev084, 89, 20, 68, by omega, by omega, endProjdev084_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop217 : b ≤ 217
    · refine ⟨endProjdev085, 89, 69, 217, by omega, by omega, endProjdev085_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev069, 89, 218, 490, by omega, by omega, endProjdev069_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop74 : b ≤ 74
    · refine ⟨endProjdev086, 89, 1, 74, by omega, by omega, endProjdev086_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    by_cases stop301 : b ≤ 301
    · refine ⟨endProjdev085, 89, 75, 301, by omega, by omega, endProjdev085_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev069, 89, 302, 490, by omega, by omega, endProjdev069_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel
  · by_cases stop131 : b ≤ 131
    · refine ⟨endProjdev087, 89, 1, 131, by omega, by omega, endProjdev087_ok, by decide +kernel, ?_⟩
      rw [ite_eq_right (by omega)]; decide +kernel
    refine ⟨endProjdev088, 89, 132, 490, by omega, by omega, endProjdev088_ok, by decide +kernel, ?_⟩
    rw [ite_eq_right (by omega)]; decide +kernel

theorem projected3201_triad8_3439_7045 {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179002 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3439)
    (hl : 3201 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3439)
    (hp : Triad p 8 a) (ha : p.degreeOf 3 = a) (hpos : 1 ≤ a) (hmax : a ≤ 490)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 23750000000000000 := by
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

#print axioms projected3201_triad8_3439_7045

end Koala7039.Projection

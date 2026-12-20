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
import ProximityPrize.SubmissionLower.ScaledRows7039C16

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

theorem proof3201_11_1 : schedule 3201 3349 11 1 60 42950000000000000 ⟨10096900000000000, 38418574999998995, 146120000000000⟩ 55023600000000000 9 sheet53 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry53_3201,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e4 : b ≤ 4
    · refine ⟨sheet9, 92, 1, 4, by omega, by omega, entry9_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet16, 94, 5, 6, by omega, by omega, entry16_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet30, 89, 7, 9, by omega, by omega, entry30_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet52, 89, 10, 11, by omega, by omega, entry52_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e14 : b ≤ 14
    · refine ⟨sheet60, 89, 12, 14, by omega, by omega, entry60_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e19 : b ≤ 19
    · refine ⟨sheet65, 89, 15, 19, by omega, by omega, entry65_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e25 : b ≤ 25
    · refine ⟨sheet71, 89, 20, 25, by omega, by omega, entry71_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e33 : b ≤ 33
    · refine ⟨sheet75, 89, 26, 33, by omega, by omega, entry75_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e43 : b ≤ 43
    · refine ⟨sheet83, 89, 34, 43, by omega, by omega, entry83_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e51 : b ≤ 51
    · refine ⟨sheet82, 89, 44, 51, by omega, by omega, entry82_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e59 : b ≤ 59
    · refine ⟨sheet96, 89, 52, 59, by omega, by omega, entry96_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet101, 89, 60, 60, by omega, by omega, entry101_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e19 : b ≤ 19
    · refine ⟨sheet53, 89, 1, 19, by omega, by omega, entry53_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e50 : b ≤ 50
    · refine ⟨sheet71, 89, 20, 50, by omega, by omega, entry71_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet82, 89, 51, 60, by omega, by omega, entry82_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e28 : b ≤ 28
    · refine ⟨sheet53, 89, 1, 28, by omega, by omega, entry53_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet75, 89, 29, 60, by omega, by omega, entry75_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e37 : b ≤ 37
    · refine ⟨sheet53, 89, 1, 37, by omega, by omega, entry53_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet83, 89, 38, 60, by omega, by omega, entry83_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_11_61 : schedule 3201 3349 11 61 70 42950000000000000 ⟨10096900000000000, 36728974999998995, 216750000000000⟩ 55376700000000000 9 sheet53 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry53_3201,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e4 : b ≤ 4
    · refine ⟨sheet9, 92, 1, 4, by omega, by omega, entry9_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet16, 94, 5, 6, by omega, by omega, entry16_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet30, 89, 7, 9, by omega, by omega, entry30_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet52, 89, 10, 11, by omega, by omega, entry52_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e14 : b ≤ 14
    · refine ⟨sheet60, 89, 12, 14, by omega, by omega, entry60_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e19 : b ≤ 19
    · refine ⟨sheet65, 89, 15, 19, by omega, by omega, entry65_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e25 : b ≤ 25
    · refine ⟨sheet71, 89, 20, 25, by omega, by omega, entry71_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e34 : b ≤ 34
    · refine ⟨sheet75, 89, 26, 34, by omega, by omega, entry75_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e44 : b ≤ 44
    · refine ⟨sheet83, 89, 35, 44, by omega, by omega, entry83_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e53 : b ≤ 53
    · refine ⟨sheet82, 89, 45, 53, by omega, by omega, entry82_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e62 : b ≤ 62
    · refine ⟨sheet96, 89, 54, 62, by omega, by omega, entry96_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e68 : b ≤ 68
    · refine ⟨sheet101, 89, 63, 68, by omega, by omega, entry101_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet104, 89, 69, 70, by omega, by omega, entry104_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e18 : b ≤ 18
    · refine ⟨sheet53, 89, 1, 18, by omega, by omega, entry53_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e38 : b ≤ 38
    · refine ⟨sheet65, 89, 19, 38, by omega, by omega, entry65_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet83, 89, 39, 70, by omega, by omega, entry83_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e27 : b ≤ 27
    · refine ⟨sheet53, 89, 1, 27, by omega, by omega, entry53_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet75, 89, 28, 70, by omega, by omega, entry75_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e36 : b ≤ 36
    · refine ⟨sheet53, 89, 1, 36, by omega, by omega, entry53_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet83, 89, 37, 70, by omega, by omega, entry83_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_11_71 : schedule 3201 3349 11 71 85 42950000000000000 ⟨10096410000000000, 37337484999998995, 277710000000000⟩ 44520100000000000 9 sheet53 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry53_3201,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e3 : b ≤ 3
    · refine ⟨sheet9, 92, 1, 3, by omega, by omega, entry9_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e4 : b ≤ 4
    · refine ⟨sheet15, 94, 4, 4, by omega, by omega, entry15_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e5 : b ≤ 5
    · refine ⟨sheet16, 94, 5, 5, by omega, by omega, entry16_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet27, 91, 6, 9, by omega, by omega, entry27_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet52, 89, 10, 11, by omega, by omega, entry52_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e14 : b ≤ 14
    · refine ⟨sheet60, 89, 12, 14, by omega, by omega, entry60_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e20 : b ≤ 20
    · refine ⟨sheet65, 89, 15, 20, by omega, by omega, entry65_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e26 : b ≤ 26
    · refine ⟨sheet71, 89, 21, 26, by omega, by omega, entry71_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e36 : b ≤ 36
    · refine ⟨sheet75, 89, 27, 36, by omega, by omega, entry75_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e48 : b ≤ 48
    · refine ⟨sheet83, 89, 37, 48, by omega, by omega, entry83_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e59 : b ≤ 59
    · refine ⟨sheet82, 89, 49, 59, by omega, by omega, entry82_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e76 : b ≤ 76
    · refine ⟨sheet101, 89, 60, 76, by omega, by omega, entry101_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e84 : b ≤ 84
    · refine ⟨sheet106, 89, 77, 84, by omega, by omega, entry106_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet99, 89, 85, 85, by omega, by omega, entry99_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e19 : b ≤ 19
    · refine ⟨sheet53, 89, 1, 19, by omega, by omega, entry53_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e53 : b ≤ 53
    · refine ⟨sheet71, 89, 20, 53, by omega, by omega, entry71_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet96, 89, 54, 85, by omega, by omega, entry96_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e28 : b ≤ 28
    · refine ⟨sheet53, 89, 1, 28, by omega, by omega, entry53_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet75, 89, 29, 85, by omega, by omega, entry75_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e38 : b ≤ 38
    · refine ⟨sheet53, 89, 1, 38, by omega, by omega, entry53_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet83, 89, 39, 85, by omega, by omega, entry83_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_11_86 : schedule 3201 3349 11 86 100 42950000000000000 ⟨10096410000000000, 37895622499998995, 217350000000000⟩ 44157900000000000 9 sheet53 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry53_3201,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e3 : b ≤ 3
    · refine ⟨sheet9, 92, 1, 3, by omega, by omega, entry9_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e4 : b ≤ 4
    · refine ⟨sheet15, 94, 4, 4, by omega, by omega, entry15_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e5 : b ≤ 5
    · refine ⟨sheet16, 94, 5, 5, by omega, by omega, entry16_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet27, 91, 6, 9, by omega, by omega, entry27_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet52, 89, 10, 11, by omega, by omega, entry52_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e14 : b ≤ 14
    · refine ⟨sheet60, 89, 12, 14, by omega, by omega, entry60_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e19 : b ≤ 19
    · refine ⟨sheet65, 89, 15, 19, by omega, by omega, entry65_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e26 : b ≤ 26
    · refine ⟨sheet71, 89, 20, 26, by omega, by omega, entry71_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e35 : b ≤ 35
    · refine ⟨sheet75, 89, 27, 35, by omega, by omega, entry75_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e46 : b ≤ 46
    · refine ⟨sheet83, 89, 36, 46, by omega, by omega, entry83_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet115, 89, 47, 100, by omega, by omega, entry115_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e19 : b ≤ 19
    · refine ⟨sheet53, 89, 1, 19, by omega, by omega, entry53_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e51 : b ≤ 51
    · refine ⟨sheet71, 89, 20, 51, by omega, by omega, entry71_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet115, 89, 52, 100, by omega, by omega, entry115_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e28 : b ≤ 28
    · refine ⟨sheet53, 89, 1, 28, by omega, by omega, entry53_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet75, 89, 29, 100, by omega, by omega, entry75_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e38 : b ≤ 38
    · refine ⟨sheet53, 89, 1, 38, by omega, by omega, entry53_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet83, 89, 39, 100, by omega, by omega, entry83_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_11_101 : schedule 3201 3349 11 101 130 42950000000000000 ⟨10096410000000000, 30976522499998995, 331690000000000⟩ 50449600000000000 7 sheet46 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry46_3201,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e3 : b ≤ 3
    · refine ⟨sheet9, 92, 1, 3, by omega, by omega, entry9_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e4 : b ≤ 4
    · refine ⟨sheet15, 94, 4, 4, by omega, by omega, entry15_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e5 : b ≤ 5
    · refine ⟨sheet16, 94, 5, 5, by omega, by omega, entry16_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e7 : b ≤ 7
    · refine ⟨sheet27, 91, 6, 7, by omega, by omega, entry27_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet61, 89, 8, 11, by omega, by omega, entry61_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e27 : b ≤ 27
    · refine ⟨sheet87, 89, 12, 27, by omega, by omega, entry87_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e72 : b ≤ 72
    · refine ⟨sheet110, 89, 28, 72, by omega, by omega, entry110_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet116, 89, 73, 130, by omega, by omega, entry116_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e15 : b ≤ 15
    · refine ⟨sheet53, 89, 1, 15, by omega, by omega, entry53_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e53 : b ≤ 53
    · refine ⟨sheet87, 89, 16, 53, by omega, by omega, entry87_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet116, 89, 54, 130, by omega, by omega, entry116_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e22 : b ≤ 22
    · refine ⟨sheet53, 89, 1, 22, by omega, by omega, entry53_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e78 : b ≤ 78
    · refine ⟨sheet87, 89, 23, 78, by omega, by omega, entry87_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet116, 89, 79, 130, by omega, by omega, entry116_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e103 : b ≤ 103
    · refine ⟨sheet87, 89, 1, 103, by omega, by omega, entry87_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet116, 89, 104, 130, by omega, by omega, entry116_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_11_131 : schedule 3201 3349 11 131 190 42950000000000000 ⟨7672270000000000, 41404607499998995, 351630000000000⟩ 35954200000000000 5 sheet46 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry46_3201,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e3 : b ≤ 3
    · refine ⟨sheet14, 93, 1, 3, by omega, by omega, entry14_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e4 : b ≤ 4
    · refine ⟨sheet15, 94, 4, 4, by omega, by omega, entry15_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e5 : b ≤ 5
    · refine ⟨sheet16, 94, 5, 5, by omega, by omega, entry16_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e10 : b ≤ 10
    · refine ⟨sheet54, 89, 6, 10, by omega, by omega, entry54_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e14 : b ≤ 14
    · refine ⟨sheet61, 89, 11, 14, by omega, by omega, entry61_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e33 : b ≤ 33
    · refine ⟨sheet87, 89, 15, 33, by omega, by omega, entry87_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e90 : b ≤ 90
    · refine ⟨sheet110, 89, 34, 90, by omega, by omega, entry110_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet117, 89, 91, 190, by omega, by omega, entry117_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e21 : b ≤ 21
    · refine ⟨sheet53, 89, 1, 21, by omega, by omega, entry53_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e65 : b ≤ 65
    · refine ⟨sheet87, 89, 22, 65, by omega, by omega, entry87_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet117, 89, 66, 190, by omega, by omega, entry117_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e31 : b ≤ 31
    · refine ⟨sheet54, 89, 1, 31, by omega, by omega, entry54_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet110, 89, 32, 190, by omega, by omega, entry110_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e126 : b ≤ 126
    · refine ⟨sheet87, 89, 1, 126, by omega, by omega, entry87_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet117, 89, 127, 190, by omega, by omega, entry117_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_11_191 : schedule 3201 3349 11 191 300 42950000000000000 ⟨5338200000000000, 40189674999998995, 410160000000000⟩ 33591100000000000 10 sheet80 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry80_3201,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e4 : b ≤ 4
    · refine ⟨sheet19, 92, 1, 4, by omega, by omega, entry19_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e10 : b ≤ 10
    · refine ⟨sheet48, 89, 5, 10, by omega, by omega, entry48_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e13 : b ≤ 13
    · refine ⟨sheet61, 89, 11, 13, by omega, by omega, entry61_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e32 : b ≤ 32
    · refine ⟨sheet87, 89, 14, 32, by omega, by omega, entry87_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e94 : b ≤ 94
    · refine ⟨sheet110, 89, 33, 94, by omega, by omega, entry110_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet117, 89, 95, 300, by omega, by omega, entry117_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e65 : b ≤ 65
    · refine ⟨sheet80, 89, 1, 65, by omega, by omega, entry80_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet117, 89, 66, 300, by omega, by omega, entry117_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e96 : b ≤ 96
    · refine ⟨sheet80, 89, 1, 96, by omega, by omega, entry80_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet117, 89, 97, 300, by omega, by omega, entry117_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e122 : b ≤ 122
    · refine ⟨sheet87, 89, 1, 122, by omega, by omega, entry87_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet117, 89, 123, 300, by omega, by omega, entry117_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof3201_11_301 : schedule 3201 3349 11 301 398 42950000000000000 ⟨3790260000000000, 45647854999998995, 368940000000000⟩ 20475000000000000 13 sheet93 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry93_3201,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e6 : b ≤ 6
    · refine ⟨sheet25, 90, 1, 6, by omega, by omega, entry25_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e13 : b ≤ 13
    · refine ⟨sheet54, 89, 7, 13, by omega, by omega, entry54_3201, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e34 : b ≤ 34
    · refine ⟨sheet87, 89, 14, 34, by omega, by omega, entry87_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e94 : b ≤ 94
    · refine ⟨sheet110, 89, 35, 94, by omega, by omega, entry110_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet121, 89, 95, 398, by omega, by omega, entry121_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e119 : b ≤ 119
    · refine ⟨sheet93, 89, 1, 119, by omega, by omega, entry93_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet121, 89, 120, 398, by omega, by omega, entry121_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e174 : b ≤ 174
    · refine ⟨sheet93, 89, 1, 174, by omega, by omega, entry93_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet121, 89, 175, 398, by omega, by omega, entry121_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e226 : b ≤ 226
    · refine ⟨sheet93, 89, 1, 226, by omega, by omega, entry93_3201, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet121, 89, 227, 398, by omega, by omega, entry121_3201, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem projected3201_11 {u del} {M : P1.ModelAt 35095 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179060 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : 3201 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3349)
    (hp : Triad p 11 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 42950000000000000 := by
  by_cases b60 : a ≤ 60
  · exact schedule_count hlo hhi hl hh proof3201_11_1 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b70 : a ≤ 70
  · exact schedule_count hlo hhi hl hh proof3201_11_61 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b85 : a ≤ 85
  · exact schedule_count hlo hhi hl hh proof3201_11_71 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b100 : a ≤ 100
  · exact schedule_count hlo hhi hl hh proof3201_11_86 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b130 : a ≤ 130
  · exact schedule_count hlo hhi hl hh proof3201_11_101 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b190 : a ≤ 190
  · exact schedule_count hlo hhi hl hh proof3201_11_131 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b300 : a ≤ 300
  · exact schedule_count hlo hhi hl hh proof3201_11_191 hp ha hp0 (by omega) (by omega) hs hz
  · exact schedule_count hlo hhi hl hh proof3201_11_301 hp ha hp0 (by omega) (by omega) hs hz

end Koala7039.Projection.Cases

import ProximityPrize.SubmissionLower.Arc119
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 24000000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
theorem sail6_18 : Page 18 6 8376 4041 31000 106 135098619649506634 := by
  refine run_page (i:=234) (x:=740429) (xs:=[
    ⟨246,740951⟩,
    ⟨281,747107⟩,
    ⟨340,766756⟩,
    ⟨422,803807⟩,
    ⟨528,860257⟩,
    ⟨657,936527⟩,
    ⟨810,1034252⟩,
    ⟨986,1153879⟩,
    ⟨1186,1296987⟩,
    ⟨1409,1463439⟩,
    ⟨1656,1654219⟩,
    ⟨1926,1868517⟩,
    ⟨2220,2106909⟩,
    ⟨2537,2368272⟩,
    ⟨2878,2660062⟩,
    ⟨3242,2979950⟩,
    ⟨3630,3320947⟩,
    ⟨4041,3682171⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_18blk0 : Coverage 18 6 8376 4041 31000 106 135098619649506634 2359278 4282801 :=
  agree (xs:=[
    ⟨8497,146,2815516,198860593185674⟩,
    ⟨8523,133,3127884,211915475944727⟩,
    ⟨8611,126,3426549,224986718024741⟩,
    ⟨8763,123,3729341,238527124454565⟩,
    ⟨8816,116,4036135,251864803778992⟩,
    ⟨8905,113,4282800,262836013560171⟩]) sail6_18 (by decide +kernel)
theorem sailPlan6_18 : Plan 18 6 :=
  assemble sail6_18 sail6_18blk0
end Aster71.Swell
end

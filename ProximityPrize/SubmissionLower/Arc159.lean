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
theorem sail6_17 : Page 17 6 8376 3918 31000 118 118582289327567198 := by
  refine run_page (i:=224) (x:=709537) (xs:=[
    ⟨255,712800⟩,
    ⟨347,743654⟩,
    ⟨499,820597⟩,
    ⟨713,950111⟩,
    ⟨988,1136195⟩,
    ⟨1324,1382651⟩,
    ⟨1720,1690354⟩,
    ⟨2178,2060596⟩,
    ⟨2697,2491382⟩,
    ⟨3277,2987986⟩,
    ⟨3918,3551362⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_17blk0 : Coverage 17 6 8376 3918 31000 118 118582289327567198 2228207 4104351 :=
  agree (xs:=[
    ⟨8337,147,2602367,177141812218584⟩,
    ⟨8420,139,2859577,187382836864298⟩,
    ⟨8478,131,3114166,197518196210900⟩,
    ⟨8604,128,3361990,207758017055681⟩,
    ⟨8643,121,3614655,217857689265527⟩,
    ⟨8751,118,3868930,228312297818179⟩,
    ⟨8908,118,4104350,238359999244273⟩]) sail6_17 (by decide +kernel)
theorem sailPlan6_17 : Plan 17 6 :=
  assemble sail6_17 sail6_17blk0
end Aster71.Swell
end

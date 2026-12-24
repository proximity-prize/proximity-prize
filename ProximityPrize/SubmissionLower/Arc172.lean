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
theorem sail7_21 : Page 21 7 6485 3090 24000 67 75598523658544138 := by
  refine run_page (i:=296) (x:=955487) (xs:=[
    ⟨502,1024782⟩,
    ⟨709,1143774⟩,
    ⟨916,1280474⟩,
    ⟨1123,1428291⟩,
    ⟨1330,1584306⟩,
    ⟨1536,1776019⟩,
    ⟨1743,1969703⟩,
    ⟨1950,2163612⟩,
    ⟨2157,2357673⟩,
    ⟨2364,2551841⟩,
    ⟨2570,2745146⟩,
    ⟨2777,2939448⟩,
    ⟨2984,3133794⟩,
    ⟨3191,3328174⟩,
    ⟨3398,3522582⟩,
    ⟨3605,3717012⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_21blk0 : Coverage 21 7 6485 3090 24000 67 75598523658544138 2752491 4996881 :=
  agree (xs:=[
    ⟨6573,96,3311600,81393151553797⟩,
    ⟨6584,87,3677441,86688143762157⟩,
    ⟨6665,83,4026900,92043213577384⟩,
    ⟨6669,77,4349459,96911700170114⟩,
    ⟨6733,74,4677619,101954347578094⟩,
    ⟨6820,72,5019756,107226198003791⟩]) sail7_21 (by decide +kernel)
theorem sailPlan7_21 : Plan 21 7 :=
  assemble sail7_21 sail7_21blk0
end Aster71.Swell
end

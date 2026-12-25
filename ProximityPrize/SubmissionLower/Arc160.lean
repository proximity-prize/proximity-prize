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
theorem sail7_17 : Page 17 7 6485 2765 24000 67 42143464432253809 := by
  refine run_page (i:=214) (x:=665210) (xs:=[
    ⟨239,667544⟩,
    ⟨314,690574⟩,
    ⟨438,750226⟩,
    ⟨613,852542⟩,
    ⟨837,999801⟩,
    ⟨1110,1195030⟩,
    ⟨1434,1441527⟩,
    ⟨1807,1752325⟩,
    ⟨2230,2123839⟩,
    ⟨2703,2539394⟩,
    ⟨3225,2998080⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_17blk0 : Coverage 17 7 6485 2765 24000 67 42143464432253809 2228207 4282801 :=
  agree (xs:=[
    ⟨6233,97,2652202,56373819686593⟩,
    ⟨6259,91,2878693,58871645879293⟩,
    ⟨6311,88,3081588,61196074597412⟩,
    ⟨6370,86,3274536,63425778309065⟩,
    ⟨6421,84,3459769,65563472481695⟩,
    ⟨6466,82,3641028,67653150093320⟩,
    ⟨6506,80,3820224,69717414697305⟩,
    ⟨6564,79,3997945,71781121910960⟩,
    ⟨6596,77,4174881,73817186254529⟩,
    ⟨6619,76,4282800,75066681016333⟩]) sail7_17 (by decide +kernel)
theorem sailPlan7_17 : Plan 17 7 :=
  assemble sail7_17 sail7_17blk0
end Aster71.Swell
end

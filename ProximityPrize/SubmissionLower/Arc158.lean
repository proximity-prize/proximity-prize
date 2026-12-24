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
theorem sail5_17 : Page 17 5 9464 4718 63000 140 121639429586612911 := by
  refine run_page (i:=217) (x:=737367) (xs:=[
    ⟨326,768265⟩,
    ⟨435,824622⟩,
    ⟨544,890345⟩,
    ⟨654,962345⟩,
    ⟨763,1037831⟩,
    ⟨872,1116634⟩,
    ⟨981,1198209⟩,
    ⟨1091,1282923⟩,
    ⟨1200,1368900⟩,
    ⟨1309,1456622⟩,
    ⟨1418,1545855⟩,
    ⟨1528,1637238⟩,
    ⟨1637,1728940⟩,
    ⟨1746,1821643⟩,
    ⟨1855,1915225⟩,
    ⟨1965,2010448⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel
theorem sail5_17blk0 : Coverage 17 5 9464 4718 63000 140 121639429586612911 2228207 3926121 :=
  agree (xs:=[
    ⟨9882,192,2674690,317142756761139⟩,
    ⟨9897,172,3004855,341233273139177⟩,
    ⟨9975,160,3318810,365343358559492⟩,
    ⟨10196,157,3632343,390486918961610⟩,
    ⟨10169,143,3956634,414815851190849⟩]) sail5_17 (by decide +kernel)
theorem sailPlan5_17 : Plan 17 5 :=
  assemble sail5_17 sail5_17blk0
end Aster71.Swell
end

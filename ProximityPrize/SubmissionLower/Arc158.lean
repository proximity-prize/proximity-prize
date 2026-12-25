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
theorem sail5_17 : Page 17 5 9464 4718 63000 126 104958070031120849 := by
  refine run_page (i:=179) (x:=576465) (xs:=[
    ⟨189,576939⟩,
    ⟨216,581845⟩,
    ⟨262,597334⟩,
    ⟨325,625829⟩,
    ⟨407,669281⟩,
    ⟨508,728533⟩,
    ⟨626,803173⟩,
    ⟨763,895288⟩,
    ⟨918,1004968⟩,
    ⟨1091,1132678⟩,
    ⟨1282,1278624⟩,
    ⟨1492,1443594⟩,
    ⟨1719,1625860⟩,
    ⟨1965,1826791⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel
theorem sail5_17blk0 : Coverage 17 5 9464 4718 63000 126 104958070031120849 2228207 3925681 :=
  agree (xs:=[
    ⟨9896,192,2686630,318253738894331⟩,
    ⟨9913,172,3020234,342594852207754⟩,
    ⟨10035,162,3341987,367533229036742⟩,
    ⟨10051,149,3654764,391401337511159⟩,
    ⟨10057,139,3925680,412393386224702⟩]) sail5_17 (by decide +kernel)
theorem sailPlan5_17 : Plan 17 5 :=
  assemble sail5_17 sail5_17blk0
end Aster71.Swell
end

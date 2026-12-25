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
theorem sail5_17 : Page 17 5 9464 4718 63000 126 107281081836223433 := by
  refine run_page (i:=186) (x:=602496) (xs:=[
    ⟨192,602653⟩,
    ⟨208,604508⟩,
    ⟨236,611303⟩,
    ⟨274,624941⟩,
    ⟨324,647312⟩,
    ⟨384,678041⟩,
    ⟨456,718447⟩,
    ⟨538,767745⟩,
    ⟨631,826864⟩,
    ⟨736,896891⟩,
    ⟨851,976856⟩,
    ⟨977,1067701⟩,
    ⟨1114,1169623⟩,
    ⟨1263,1283496⟩,
    ⟨1422,1407812⟩,
    ⟨1592,1543284⟩,
    ⟨1773,1689831⟩,
    ⟨1965,1847347⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel
theorem sail5_17blk0 : Coverage 17 5 9464 4718 63000 126 107281081836223433 2228207 3925901 :=
  agree (xs:=[
    ⟨9902,192,2692680,318730402847952⟩,
    ⟨9921,172,3029049,343276392803807⟩,
    ⟨10046,162,3354635,368509010444643⟩,
    ⟨10064,149,3670890,392637766404256⟩,
    ⟨10056,139,3925900,412293445462999⟩]) sail5_17 (by decide +kernel)
theorem sailPlan5_17 : Plan 17 5 :=
  assemble sail5_17 sail5_17blk0
end Aster71.Swell
end

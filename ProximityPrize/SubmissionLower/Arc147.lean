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
theorem sail5_14 : Page 14 5 9464 4277 63000 140 80960332315848541 := by
  refine run_page (i:=196) (x:=665445) (xs:=[
    ⟨295,693778⟩,
    ⟨394,745123⟩,
    ⟨493,804938⟩,
    ⟨592,869826⟩,
    ⟨691,938458⟩,
    ⟨790,1010105⟩,
    ⟨889,1084273⟩,
    ⟨989,1161365⟩,
    ⟨1088,1239531⟩,
    ⟨1187,1319281⟩,
    ⟨1286,1400401⟩,
    ⟨1385,1482711⟩,
    ⟨1484,1566059⟩,
    ⟨1583,1650313⟩,
    ⟨1682,1735363⟩,
    ⟨1782,1821982⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel
theorem sail5_14blk0 : Coverage 14 5 9464 4277 63000 140 80960332315848541 1834994 3390741 :=
  agree (xs:=[
    ⟨9206,195,2015515,214299705842934⟩,
    ⟨9288,188,2169346,223565468684677⟩,
    ⟨9372,182,2323941,232910304360190⟩,
    ⟨9445,176,2477928,242222253710865⟩,
    ⟨9510,170,2634371,251670110888581⟩,
    ⟨9641,169,2787665,261209459081738⟩,
    ⟨9625,159,2947010,270585382160886⟩,
    ⟨9717,156,3108803,280489135001759⟩,
    ⟨9788,152,3274133,290542396415261⟩,
    ⟨9855,148,3443548,300836399242591⟩]) sail5_14 (by decide +kernel)
theorem sailPlan5_14 : Plan 14 5 :=
  assemble sail5_14 sail5_14blk0
end Aster71.Swell
end

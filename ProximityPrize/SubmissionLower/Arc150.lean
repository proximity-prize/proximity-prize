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
theorem sail5_15 : Page 15 5 9464 4424 63000 140 79843550289433766 := by
  refine run_page (i:=166) (x:=534487) (xs:=[
    ⟨175,534916⟩,
    ⟨201,539695⟩,
    ⟨244,554320⟩,
    ⟨303,581146⟩,
    ⟨380,622096⟩,
    ⟨475,677998⟩,
    ⟨586,748415⟩,
    ⟨714,834706⟩,
    ⟨860,938269⟩,
    ⟨1022,1058127⟩,
    ⟨1202,1195945⟩,
    ⟨1399,1350977⟩,
    ⟨1612,1522258⟩,
    ⟨1843,1711175⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel
theorem sail5_15blk0 : Coverage 15 5 9464 4424 63000 140 79843550289433766 1966065 3568801 :=
  agree (xs:=[
    ⟨9463,193,2272915,247648991811274⟩,
    ⟨9481,178,2485296,261130277457188⟩,
    ⟨9616,173,2696519,275218733486923⟩,
    ⟨9739,168,2907569,289284973274671⟩,
    ⟨9851,163,3119520,303403260453248⟩,
    ⟨9970,159,3331407,317598030530220⟩,
    ⟨9945,148,3550908,331674159162293⟩,
    ⟨9960,148,3568800,332896827959226⟩]) sail5_15 (by decide +kernel)
theorem sailPlan5_15 : Plan 15 5 :=
  assemble sail5_15 sail5_15blk0
end Aster71.Swell
end

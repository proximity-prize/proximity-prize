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
theorem sail5_16 : Page 16 5 9464 4571 63000 140 93751657988293135 := by
  refine run_page (i:=179) (x:=580671) (xs:=[
    ⟨194,581650⟩,
    ⟨237,592230⟩,
    ⟨308,621849⟩,
    ⟨408,674416⟩,
    ⟨536,750856⟩,
    ⟨693,853344⟩,
    ⟨878,982832⟩,
    ⟨1092,1141160⟩,
    ⟨1334,1328096⟩,
    ⟨1605,1544379⟩,
    ⟨1904,1788857⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel
theorem sail5_16blk0 : Coverage 16 5 9464 4571 63000 140 93751657988293135 2097136 3747451 :=
  agree (xs:=[
    ⟨9639,189,2488242,281280415460397⟩,
    ⟨9730,176,2766220,300856971287238⟩,
    ⟨9887,170,3028783,319987958844688⟩,
    ⟨9956,160,3296327,338907856474492⟩,
    ⟨9995,150,3563854,357880749216449⟩,
    ⟨10045,145,3747450,371128306772849⟩]) sail5_16 (by decide +kernel)
theorem sailPlan5_16 : Plan 16 5 :=
  assemble sail5_16 sail5_16blk0
end Aster71.Swell
end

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
theorem sail9_17 : Page 17 9 5966 2305 16830 35 36159935102812960 := by
  refine run_page (i:=238) (x:=719597) (xs:=[
    ⟨265,722001⟩,
    ⟨345,745908⟩,
    ⟨478,809077⟩,
    ⟨664,952798⟩,
    ⟨904,1158027⟩,
    ⟨1196,1411385⟩,
    ⟨1542,1713472⟩,
    ⟨1941,2062860⟩,
    ⟨2393,2459258⟩,
    ⟨2899,2903384⟩,
    ⟨3457,3393390⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail9_17blk0 : Coverage 17 9 5966 2305 16830 35 36159935102812960 2228207 4527769 :=
  agree (xs:=[
    ⟨5494,69,2819911,38397766270898⟩,
    ⟨5515,65,3050465,39795585533561⟩,
    ⟨5565,64,3235394,40979659050893⟩,
    ⟨5586,62,3399092,42007218159343⟩,
    ⟨5620,61,3552540,42983880899578⟩,
    ⟨5649,60,3696392,43898554365552⟩,
    ⟨5673,59,3830168,44751106986830⟩,
    ⟨5716,59,3958057,45575173360834⟩,
    ⟨5734,58,4080388,46350135751428⟩,
    ⟨5749,57,4197708,47096083037935⟩,
    ⟨5786,57,4311546,47830214110234⟩,
    ⟨5797,56,4422456,48532000169567⟩,
    ⟨5805,55,4527768,49200905781697⟩]) sail9_17 (by decide +kernel)
theorem sail9_17blk13 : Coverage 17 9 5966 2305 16830 35 36159935102812960 4527769 4639701 :=
  agree (xs:=[
    ⟨5837,55,4629739,49857382686989⟩,
    ⟨5841,55,4639700,49939719503474⟩]) sail9_17 (by decide +kernel)
theorem sailPlan9_17 : Plan 17 9 :=
  assemble sail9_17 (Coverage.join sail9_17blk0 sail9_17blk13)
end Aster71.Swell
end

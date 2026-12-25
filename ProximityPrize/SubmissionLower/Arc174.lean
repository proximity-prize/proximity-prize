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
theorem sail9_16 : Page 16 9 6238 2366 17905 36 39973400416782819 := by
  refine run_page (i:=241) (x:=732174) (xs:=[
    ⟨269,734626⟩,
    ⟨351,759234⟩,
    ⟨488,824539⟩,
    ⟨679,969032⟩,
    ⟨925,1179621⟩,
    ⟨1226,1440937⟩,
    ⟨1581,1750982⟩,
    ⟨1991,2110071⟩,
    ⟨2456,2517918⟩,
    ⟨2975,2973489⟩,
    ⟨3549,3477573⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail9_16blk0 : Coverage 16 9 6238 2366 17905 36 39973400416782819 2097136 4230142 :=
  agree (xs:=[
    ⟨5683,72,2673921,43157479010590⟩,
    ⟨5709,68,2898920,44715138547504⟩,
    ⟨5761,67,3078710,46022700410336⟩,
    ⟨5782,65,3230219,47108897967630⟩,
    ⟨5814,64,3368496,48109596660107⟩,
    ⟨5841,63,3497153,49039528145996⟩,
    ⟨5884,63,3617049,49919115455557⟩,
    ⟨5904,62,3731865,50746139856918⟩,
    ⟨5920,61,3838872,51518703465964⟩,
    ⟨5956,61,3942489,52277991314865⟩,
    ⟨5968,60,4043001,53001362884042⟩,
    ⟨5977,59,4137942,53688970064613⟩,
    ⟨6008,59,4230141,54360077558134⟩]) sail9_16 (by decide +kernel)
theorem sail9_16blk13 : Coverage 16 9 6238 2366 17905 36 39973400416782819 4230142 4461251 :=
  agree (xs:=[
    ⟨6013,58,4317764,54994197206805⟩,
    ⟨6042,58,4405477,55632347839812⟩,
    ⟨6061,58,4461250,56054549983182⟩]) sail9_16 (by decide +kernel)
theorem sailPlan9_16 : Plan 16 9 :=
  assemble sail9_16 (Coverage.join sail9_16blk0 sail9_16blk13)
end Aster71.Swell
end

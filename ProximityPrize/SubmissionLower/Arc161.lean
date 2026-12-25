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
theorem sail8_17 : Page 17 8 5404 2218 16000 60 21720825631625038 := by
  refine run_page (i:=182) (x:=557536) (xs:=[
    ⟨197,558586⟩,
    ⟨239,568706⟩,
    ⟨310,597773⟩,
    ⟨409,649343⟩,
    ⟨536,725003⟩,
    ⟨692,826993⟩,
    ⟨876,956171⟩,
    ⟨1089,1114215⟩,
    ⟨1329,1299936⟩,
    ⟨1598,1522580⟩,
    ⟨1896,1782528⟩,
    ⟨2221,2066099⟩,
    ⟨2575,2375022⟩,
    ⟨2957,2708415⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_17blk0 : Coverage 17 8 5404 2218 16000 60 21720825631625038 2228207 4461001 :=
  agree (xs:=[
    ⟨5083,71,2743997,27187122459132⟩,
    ⟨5127,68,2979149,28347737502084⟩,
    ⟨5151,65,3181605,29345362316579⟩,
    ⟨5181,63,3366154,30268101392294⟩,
    ⟨5225,62,3544962,31171105788562⟩,
    ⟨5264,61,3715147,32032501727671⟩,
    ⟨5299,60,3879212,32861942661918⟩,
    ⟨5352,60,4034250,33659568560297⟩,
    ⟨5398,60,4168811,34361996894002⟩,
    ⟨5436,60,4279970,34947959029918⟩,
    ⟨5466,60,4367728,35413197005256⟩,
    ⟨5489,60,4435008,35771426591929⟩,
    ⟨5498,60,4461000,35911964256652⟩]) sail8_17 (by decide +kernel)
theorem sailPlan8_17 : Plan 17 8 :=
  assemble sail8_17 sail8_17blk0
end Aster71.Swell
end

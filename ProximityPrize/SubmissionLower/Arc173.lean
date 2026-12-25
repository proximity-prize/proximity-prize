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
theorem sail8_21 : Page 21 8 5404 2415 16000 60 31859335468680340 := by
  refine run_page (i:=218) (x:=664829) (xs:=[
    ⟨243,667135⟩,
    ⟨318,689890⟩,
    ⟨442,749222⟩,
    ⟨615,850207⟩,
    ⟨839,997533⟩,
    ⟨1112,1193049⟩,
    ⟨1434,1440516⟩,
    ⟨1806,1766898⟩,
    ⟨2228,2137424⟩,
    ⟨2699,2551141⟩,
    ⟨3220,3008887⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_21blk0 : Coverage 21 8 5404 2415 16000 60 31859335468680340 2752491 5175051 :=
  agree (xs:=[
    ⟨5340,71,3388943,36506105854139⟩,
    ⟨5353,65,3736485,38558804452599⟩,
    ⟨5422,63,4047122,40523352813873⟩,
    ⟨5455,60,4345029,42370209316246⟩,
    ⟨5550,60,4622943,44182744581867⟩,
    ⟨5630,60,4856976,45733380426437⟩,
    ⟨5692,60,5038351,46954137190033⟩,
    ⟨5737,60,5169995,47850650876755⟩,
    ⟨5739,60,5175050,47890625255351⟩]) sail8_21 (by decide +kernel)
theorem sailPlan8_21 : Plan 21 8 :=
  assemble sail8_21 sail8_21blk0
end Aster71.Swell
end

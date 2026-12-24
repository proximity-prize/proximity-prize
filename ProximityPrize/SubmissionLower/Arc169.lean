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
theorem sail8_20 : Page 20 8 5404 2360 16000 60 32409001938675772 := by
  refine run_page (i:=247) (x:=785979) (xs:=[
    ⟨428,848665⟩,
    ⟨609,954526⟩,
    ⟨790,1075919⟩,
    ⟨971,1207102⟩,
    ⟨1152,1345451⟩,
    ⟨1334,1501474⟩,
    ⟨1515,1670914⟩,
    ⟨1696,1840528⟩,
    ⟨1877,2010259⟩,
    ⟨2058,2180072⟩,
    ⟨2240,2350884⟩,
    ⟨2421,2520802⟩,
    ⟨2602,2690755⟩,
    ⟨2783,2860735⟩,
    ⟨2964,3030737⟩,
    ⟨3146,3201696⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_20blk0 : Coverage 20 8 5404 2360 16000 60 32409001938675772 2621420 4996881 :=
  agree (xs:=[
    ⟨5249,71,3162300,33373226888110⟩,
    ⟨5267,66,3449774,34994040363759⟩,
    ⟨5323,64,3711129,36542387182808⟩,
    ⟨5368,62,3957919,38000515088480⟩,
    ⟨5406,60,4200412,39431528458284⟩,
    ⟨5484,60,4428607,40823848823884⟩,
    ⟨5552,60,4627546,42054167359238⟩,
    ⟨5606,60,4785527,43048019977448⟩,
    ⟨5647,60,4905475,43808024551386⟩,
    ⟨5678,60,4996168,44385684194150⟩,
    ⟨5700,60,5060531,44797182997006⟩]) sail8_20 (by decide +kernel)
theorem sailPlan8_20 : Plan 20 8 :=
  assemble sail8_20 sail8_20blk0
end Aster71.Swell
end

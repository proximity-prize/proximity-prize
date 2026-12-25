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
theorem sail8_15 : Page 15 8 5404 2140 16000 60 18782657792535920 := by
  refine run_page (i:=175) (x:=540514) (xs:=[
    ⟨198,542890⟩,
    ⟨264,564221⟩,
    ⟨375,619211⟩,
    ⟨530,711898⟩,
    ⟨729,845393⟩,
    ⟨972,1022383⟩,
    ⟨1260,1244920⟩,
    ⟨1592,1519368⟩,
    ⟨1968,1849654⟩,
    ⟨2389,2219560⟩,
    ⟨2853,2627305⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_15blk0 : Coverage 15 8 5404 2140 16000 60 18782657792535920 1966065 4045448 :=
  agree (xs:=[
    ⟨4989,72,2473070,24040408292456⟩,
    ⟨5013,68,2681253,24949547732652⟩,
    ⟨5049,66,2858588,25753150071608⟩,
    ⟨5090,65,3013473,26467104430257⟩,
    ⟨5108,63,3159314,27126253846909⟩,
    ⟨5138,62,3295190,27750068791695⟩,
    ⟨5184,62,3425487,28354392426321⟩,
    ⟨5208,61,3550578,28927859031107⟩,
    ⟨5229,60,3670994,29479238916327⟩,
    ⟨5268,60,3785085,30011666204964⟩,
    ⟨5303,60,3887475,30492765193458⟩,
    ⟨5333,60,3975237,30910128341673⟩,
    ⟨5357,60,4045447,31246221713065⟩]) sail8_15 (by decide +kernel)
theorem sail8_15blk13 : Coverage 15 8 5404 2140 16000 60 18782657792535920 4045448 4104351 :=
  agree (xs:=[
    ⟨5376,60,4101030,31513297536485⟩,
    ⟨5378,60,4104350,31541461827354⟩]) sail8_15 (by decide +kernel)
theorem sailPlan8_15 : Plan 15 8 :=
  assemble sail8_15 (Coverage.join sail8_15blk0 sail8_15blk13)
end Aster71.Swell
end

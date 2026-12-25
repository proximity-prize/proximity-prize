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
theorem sail8_14 : Page 14 8 5404 2106 16000 60 17399878239173941 := by
  refine run_page (i:=167) (x:=519421) (xs:=[
    ⟨189,521567⟩,
    ⟨255,543002⟩,
    ⟨364,597413⟩,
    ⟨517,689418⟩,
    ⟨713,821552⟩,
    ⟨953,997130⟩,
    ⟨1237,1217393⟩,
    ⟨1564,1485876⟩,
    ⟨1935,1811795⟩,
    ⟨2350,2176447⟩,
    ⟨2808,2578933⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_14blk0 : Coverage 14 8 5404 2106 16000 60 17399878239173941 1834994 3815117 :=
  agree (xs:=[
    ⟨4934,72,2336826,22673169041898⟩,
    ⟨4959,68,2539696,23526005156795⟩,
    ⟨5007,67,2703706,24250103818490⟩,
    ⟨5030,65,2849260,24880894473619⟩,
    ⟨5063,64,2984421,25474601054006⟩,
    ⟨5090,63,3107077,26014212640599⟩,
    ⟨5114,62,3225128,26532028389661⟩,
    ⟨5135,61,3338353,27027426821154⟩,
    ⟨5153,60,3446515,27501642228156⟩,
    ⟨5189,60,3551829,27968072969771⟩,
    ⟨5223,60,3651293,28413363983740⟩,
    ⟨5253,60,3739056,28808669817195⟩,
    ⟨5279,60,3815116,29153061667556⟩]) sail8_14 (by decide +kernel)
theorem sail8_14blk13 : Coverage 14 8 5404 2106 16000 60 17399878239173941 3815117 3925901 :=
  agree (xs:=[
    ⟨5301,60,3879475,29445752602235⟩,
    ⟨5317,60,3925900,29659348199595⟩]) sail8_14 (by decide +kernel)
theorem sailPlan8_14 : Plan 14 8 :=
  assemble sail8_14 (Coverage.join sail8_14blk0 sail8_14blk13)
end Aster71.Swell
end

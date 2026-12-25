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
theorem sail8_18 : Page 18 8 5404 2262 16000 60 24127642302196765 := by
  refine run_page (i:=197) (x:=604600) (xs:=[
    ⟨221,606888⟩,
    ⟨291,628615⟩,
    ⟨407,684777⟩,
    ⟨570,780695⟩,
    ⟨780,919739⟩,
    ⟨1036,1104126⟩,
    ⟨1339,1336100⟩,
    ⟨1689,1633739⟩,
    ⟨2085,1981509⟩,
    ⟨2527,2369805⟩,
    ⟨3016,2799475⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_18blk0 : Coverage 18 8 5404 2262 16000 60 24127642302196765 2359278 4639701 :=
  agree (xs:=[
    ⟨5144,71,2897701,29127628330170⟩,
    ⟨5179,67,3162790,30483524750828⟩,
    ⟨5208,64,3390568,31671300902908⟩,
    ⟨5264,63,3600429,32793799288149⟩,
    ⟨5292,61,3798691,33838705048548⟩,
    ⟨5337,60,3993385,34875874305807⟩,
    ⟨5398,60,4171835,35848321951405⟩,
    ⟨5452,60,4329807,36717745691614⟩,
    ⟨5496,60,4458525,37432983189381⟩,
    ⟨5530,60,4557989,37993165981788⟩,
    ⟨5556,60,4634050,38423564360151⟩,
    ⟨5558,60,4639700,38456743609798⟩]) sail8_18 (by decide +kernel)
theorem sailPlan8_18 : Plan 18 8 :=
  assemble sail8_18 sail8_18blk0
end Aster71.Swell
end

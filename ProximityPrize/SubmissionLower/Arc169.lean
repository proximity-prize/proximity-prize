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
theorem sail8_20 : Page 20 8 5404 2360 16000 60 28898202752503865 := by
  refine run_page (i:=210) (x:=642492) (xs:=[
    ⟨235,644815⟩,
    ⟨308,667162⟩,
    ⟨429,725298⟩,
    ⟨599,824841⟩,
    ⟨817,968580⟩,
    ⟨1084,1160187⟩,
    ⟨1399,1400611⟩,
    ⟨1763,1717519⟩,
    ⟨2176,2080171⟩,
    ⟨2637,2485126⟩,
    ⟨3146,2932344⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_20blk0 : Coverage 20 8 5404 2360 16000 60 28898202752503865 2621420 4996601 :=
  agree (xs:=[
    ⟨5277,71,3230978,33809625567253⟩,
    ⟨5303,66,3544881,35579053143543⟩,
    ⟨5343,63,3824800,37215200049528⟩,
    ⟨5391,61,4087863,38774792230105⟩,
    ⟨5454,60,4339955,40286185359366⟩,
    ⟨5532,60,4568137,41689602306670⟩,
    ⟨5595,60,4752438,42844904359638⟩,
    ⟨5643,60,4892858,43733675880150⟩,
    ⟨5679,60,4996600,44404361023061⟩]) sail8_20 (by decide +kernel)
theorem sailPlan8_20 : Plan 20 8 :=
  assemble sail8_20 sail8_20blk0
end Aster71.Swell
end

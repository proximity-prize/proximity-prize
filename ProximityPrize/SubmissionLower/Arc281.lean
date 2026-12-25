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
theorem sail9_7 : Page .std 7 9 7000 2593 31500 62 50056779069645998 := by
  refine run_page (i:=256) (x:=842837) (xs:=[
    ⟨286,845787⟩,
    ⟨376,875131⟩,
    ⟨526,951544⟩,
    ⟨736,1081090⟩,
    ⟨1006,1267960⟩,
    ⟨1336,1525401⟩,
    ⟨1727,1886041⟩,
    ⟨2177,2301661⟩,
    ⟨2688,2773928⟩,
    ⟨3258,3300902⟩,
    ⟨3889,3884382⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail9_7blk0 : Coverage 7 9 7000 2593 31500 62 50056779069645998 917497 2854897 :=
  agree (xs:=[
    ⟨5957,90,1561225,53425150182424⟩,
    ⟨6028,85,1802057,55933239391508⟩,
    ⟨6093,83,1984163,57894605370618⟩,
    ⟨6140,81,2135983,59525338026794⟩,
    ⟨6190,80,2273081,61004480538526⟩,
    ⟨6232,79,2395763,62332958154047⟩,
    ⟨6268,78,2507999,63541363167966⟩,
    ⟨6300,77,2613962,64682157404902⟩,
    ⟨6327,76,2711091,65730864561473⟩,
    ⟨6352,75,2806081,66751463314990⟩,
    ⟨6162,62,2854896,67211839901098⟩]) sail9_7 (by decide +kernel)
theorem sail9_7Plan : ModePlan .std 7 9 :=
  assemble sail9_7 sail9_7blk0
end Aster71.Swell
end

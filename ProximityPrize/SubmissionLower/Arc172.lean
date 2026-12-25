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
theorem sail7_21 : Page 21 7 6485 3090 24000 67 67008837002434358 := by
  refine run_page (i:=251) (x:=775672) (xs:=[
    ⟨279,778199⟩,
    ⟨362,802943⟩,
    ⟨501,868656⟩,
    ⟨695,980754⟩,
    ⟨944,1142810⟩,
    ⟨1249,1359021⟩,
    ⟨1610,1637723⟩,
    ⟨2026,2002704⟩,
    ⟨2497,2416255⟩,
    ⟨3023,2878288⟩,
    ⟨3605,3389633⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_21blk0 : Coverage 21 7 6485 3090 24000 67 67008837002434358 2752491 4996601 :=
  agree (xs:=[
    ⟨6604,96,3367963,82339032700737⟩,
    ⟨6624,87,3757816,87978779995543⟩,
    ⟨6711,83,4123839,93598486751320⟩,
    ⟨6778,79,4481852,99075744026020⟩,
    ⟨6856,76,4839083,104578145446264⟩,
    ⟨6896,75,4996600,107034916420986⟩]) sail7_21 (by decide +kernel)
theorem sailPlan7_21 : Plan 21 7 :=
  assemble sail7_21 sail7_21blk0
end Aster71.Swell
end

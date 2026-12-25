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
theorem sail7_15 : Page 15 7 6485 2630 24000 67 34045614360742097 := by
  refine run_page (i:=196) (x:=612542) (xs:=[
    ⟨220,614811⟩,
    ⟨291,637007⟩,
    ⟨410,694947⟩,
    ⟨576,792836⟩,
    ⟨790,934531⟩,
    ⟨1051,1122399⟩,
    ⟨1360,1358800⟩,
    ⟨1716,1647859⟩,
    ⟨2119,2001860⟩,
    ⟨2570,2398124⟩,
    ⟨3068,2835748⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_15blk0 : Coverage 15 7 6485 2630 24000 67 34045614360742097 1966065 3894695 :=
  agree (xs:=[
    ⟨6062,97,2338150,47581899493224⟩,
    ⟨6088,92,2516294,49316071591189⟩,
    ⟨6138,90,2670688,50874105376159⟩,
    ⟨6177,88,2809965,52279631628137⟩,
    ⟨6208,86,2939237,53582294182356⟩,
    ⟨6270,86,3066408,54885978313838⟩,
    ⟨6294,84,3190059,56126107134652⟩,
    ⟨6314,82,3311070,57341467903053⟩,
    ⟨6369,82,3429320,58554234321569⟩,
    ⟨6384,80,3548211,59742781797390⟩,
    ⟨6395,78,3664086,60907013164625⟩,
    ⟨6446,78,3779288,62088958406318⟩,
    ⟨6475,77,3894694,63256067087496⟩]) sail7_15 (by decide +kernel)
theorem sail7_15blk13 : Coverage 15 7 6485 2630 24000 67 34045614360742097 3894695 3925901 :=
  agree (xs:=[
    ⟨6489,77,3925900,63584310105558⟩]) sail7_15 (by decide +kernel)
theorem sailPlan7_15 : Plan 15 7 :=
  assemble sail7_15 (Coverage.join sail7_15blk0 sail7_15blk13)
end Aster71.Swell
end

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
theorem sail9_14 : Page .std 14 9 7000 2612 31500 62 61119036983550655 := by
  refine run_page (i:=293) (x:=952339) (xs:=[
    ⟨322,954703⟩,
    ⟨412,981359⟩,
    ⟨562,1053923⟩,
    ⟨772,1179210⟩,
    ⟨1041,1360402⟩,
    ⟨1371,1633505⟩,
    ⟨1760,1991564⟩,
    ⟨2210,2406697⟩,
    ⟨2719,2876783⟩,
    ⟨3288,3402596⟩,
    ⟨3918,3984977⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail9_14blk0 : Coverage 14 9 7000 2612 31500 62 61119036983550655 1834994 3703573 :=
  agree (xs:=[
    ⟨6258,83,2345575,62692342953720⟩,
    ⟨6283,78,2553492,64854566114572⟩,
    ⟨6342,77,2721803,66709477802631⟩,
    ⟨6369,75,2858066,68195068120735⟩,
    ⟨6405,74,2982452,69558608397032⟩,
    ⟨6451,74,3091889,70778985154699⟩,
    ⟨6457,72,3192562,71870610150024⟩,
    ⟨6477,71,3287125,72908304330140⟩,
    ⟨6514,71,3378819,73921604498122⟩,
    ⟨6529,70,3464771,74860804943717⟩,
    ⟨6562,70,3547704,75780354247897⟩,
    ⟨6573,69,3627101,76648695480589⟩,
    ⟨6603,69,3703572,77493774325038⟩]) sail9_14 (by decide +kernel)
theorem sail9_14blk13 : Coverage 14 9 7000 2612 31500 62 61119036983550655 3703573 4103914 :=
  agree (xs:=[
    ⟨6610,68,3776035,78290383809072⟩,
    ⟨6637,68,3845855,79061877413857⟩,
    ⟨6641,67,3913605,79805780763044⟩,
    ⟨6666,67,3979204,80530386190821⟩,
    ⟨6690,67,4042180,81228615756764⟩,
    ⟨6597,62,4103348,81865569772219⟩,
    ⟨6598,62,4103913,81895000745756⟩]) sail9_14 (by decide +kernel)
theorem sail9_14Plan : ModePlan .std 14 9 :=
  assemble sail9_14 (Coverage.join sail9_14blk0 sail9_14blk13)
end Aster71.Swell
end

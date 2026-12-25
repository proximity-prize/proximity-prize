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
theorem sail9_12 : Page .std 12 9 7000 2630 31500 62 58341116526032658 := by
  refine run_page (i:=271) (x:=886164) (xs:=[
    ⟨301,888881⟩,
    ⟨392,917512⟩,
    ⟨544,993587⟩,
    ⟨756,1122960⟩,
    ⟨1030,1311042⟩,
    ⟨1364,1579408⟩,
    ⟨1758,1942547⟩,
    ⟨2214,2363529⟩,
    ⟨2730,2840293⟩,
    ⟨3307,3373649⟩,
    ⟨3945,3963536⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail9_12blk0 : Coverage 12 9 7000 2630 31500 62 58341116526032658 1572852 3613161 :=
  agree (xs:=[
    ⟨6197,86,2133246,61242482497471⟩,
    ⟨6241,81,2363750,63673339758023⟩,
    ⟨6293,79,2540008,65634460800131⟩,
    ⟨6328,77,2686416,67263506027227⟩,
    ⟨6371,76,2821563,68773937948489⟩,
    ⟨6406,75,2941484,70121787460023⟩,
    ⟨6436,74,3052708,71367019372167⟩,
    ⟨6463,73,3159704,72560581911457⟩,
    ⟨6504,73,3258564,73682385450079⟩,
    ⟨6525,72,3355180,74756582045147⟩,
    ⟨6542,71,3444567,75757884934221⟩,
    ⟨6557,70,3531446,76729191073760⟩,
    ⟨6569,69,3613160,77641804895631⟩]) sail9_12 (by decide +kernel)
theorem sail9_12blk13 : Coverage 12 9 7000 2630 31500 62 58341116526032658 3613161 3747052 :=
  agree (xs:=[
    ⟨6601,69,3694729,78559766313087⟩,
    ⟨6473,62,3747051,79106992782268⟩]) sail9_12 (by decide +kernel)
theorem sail9_12Plan : ModePlan .std 12 9 :=
  assemble sail9_12 (Coverage.join sail9_12blk0 sail9_12blk13)
end Aster71.Swell
end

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
theorem sail7_17 : Page 17 7 6485 2765 24000 67 47329666391196707 := by
  refine run_page (i:=252) (x:=818974) (xs:=[
    ⟨437,882814⟩,
    ⟨623,991266⟩,
    ⟨809,1115450⟩,
    ⟨995,1249571⟩,
    ⟨1181,1391017⟩,
    ⟨1366,1537322⟩,
    ⟨1552,1703552⟩,
    ⟨1738,1877945⟩,
    ⟨1924,2052441⟩,
    ⟨2110,2227008⟩,
    ⟨2295,2400688⟩,
    ⟨2481,2575345⟩,
    ⟨2667,2750031⟩,
    ⟨2853,2924740⟩,
    ⟨3039,3099467⟩,
    ⟨3225,3274209⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_17blk0 : Coverage 17 7 6485 2765 24000 67 47329666391196707 2228207 4283041 :=
  agree (xs:=[
    ⟨6198,97,2589093,55601879093856⟩,
    ⟨6247,93,2794310,57913204828928⟩,
    ⟨6258,88,2976013,59948138508403⟩,
    ⟨6309,86,3150131,61956484961712⟩,
    ⟨6373,85,3320119,63936610744942⟩,
    ⟨6434,84,3487808,65886890463982⟩,
    ⟨6451,81,3654142,67780270573168⟩,
    ⟨6461,78,3817297,69644001883070⟩,
    ⟨6535,78,3984462,71595501450198⟩,
    ⟨6562,76,4151762,73519476475719⟩,
    ⟨6559,73,4314763,75382229574712⟩]) sail7_17 (by decide +kernel)
theorem sailPlan7_17 : Plan 17 7 :=
  assemble sail7_17 sail7_17blk0
end Aster71.Swell
end

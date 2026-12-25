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
theorem sail5_17 : Page .std 17 5 9000 4501 58500 108 91521714017736210 := by
  refine run_page (i:=172) (x:=578224) (xs:=[
    ⟨186,579212⟩,
    ⟨228,590202⟩,
    ⟨298,621299⟩,
    ⟨397,676677⟩,
    ⟨523,756695⟩,
    ⟨678,864257⟩,
    ⟨861,1000364⟩,
    ⟨1072,1166091⟩,
    ⟨1312,1362670⟩,
    ⟨1579,1588329⟩,
    ⟨1875,1844317⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel
theorem sail5_17blk0 : Coverage 17 5 9000 4501 58500 108 91521714017736210 2228207 3925483 :=
  agree (xs:=[
    ⟨9310,178,2655596,259229557152792⟩,
    ⟨9379,163,2977889,279269850941839⟩,
    ⟨9533,156,3287794,299384180601061⟩,
    ⟨9686,150,3601111,319717251347622⟩,
    ⟨9759,141,3924081,340240953865511⟩,
    ⟨9026,108,3925482,339163246269872⟩]) sail5_17 (by decide +kernel)
theorem sail5_17Plan : ModePlan .std 17 5 :=
  assemble sail5_17 sail5_17blk0
end Aster71.Swell
end

import ProximityPrize.SubmissionLower.BevelPlans
import ProximityPrize.SubmissionLower.OrdinaryBank
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
private def ns_ord7_21 : List Node := [⟨157,833275⟩,⟨226,859189⟩,⟨316,902469⟩,⟨422,960440⟩,⟨540,1030799⟩,⟨590,1033783⟩,⟨652,1047381⟩,⟨717,1070179⟩,⟨800,1108663⟩,⟨887,1157292⟩,⟨979,1215464⟩,⟨1075,1281657⟩,⟨1193,1368717⟩,⟨1317,1465219⟩,⟨1466,1586264⟩,⟨1767,1869113⟩,⟨2166,2246242⟩,⟨2708,2760543⟩,⟨3605,3614031⟩]
theorem card_ord7_21 : Card 21 7 6485 3090 24000 67 71212304864748965 := by
  have hp : pageMix 21 7 6485 3090 24000 67 111 824592 ns_ord7_21=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord7_21_0 : Coverage 21 7 6485 3090 3090 3090 7 7 24000 67 71212304864748965 2752491 4994977 0 7 :=
  agree (xs:=[⟨6525,96,3218783,79938480286045,0⟩,⟨6565,89,3552099,84866402496276,0⟩,⟨6637,85,3868865,89714202295117,0⟩,⟨6694,81,4183903,94521356570850,0⟩,⟨6763,78,4500393,99396359522560,0⟩,⟨6851,76,4822392,104392714559551,0⟩,⟨6906,73,4994976,109454618937692,0⟩]) (by decide +kernel)

theorem plan_ord7_21 : PlanB 21 7 :=
  ⟨6485,3090,24000,67,71212304864748965,card_ord7_21,pass_ord7_21_0⟩
end Aster71.Bevel

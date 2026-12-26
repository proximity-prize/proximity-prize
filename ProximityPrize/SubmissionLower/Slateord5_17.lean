import ProximityPrize.SubmissionLower.BevelPlans
import ProximityPrize.SubmissionLower.OrdinaryBank
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
private def ns_ord5_17 : List Node := [⟨127,668910⟩,⟨180,688911⟩,⟨249,721988⟩,⟨337,770064⟩,⟨434,828009⟩,⟨470,829683⟩,⟨514,838480⟩,⟨560,853316⟩,⟨617,877789⟩,⟨677,909070⟩,⟨740,946516⟩,⟨817,997106⟩,⟨897,1053896⟩,⟨982,1117780⟩,⟨1083,1197262⟩,⟨1203,1295442⟩,⟨1329,1401755⟩,⟨1491,1541955⟩,⟨1679,1708195⟩,⟨1965,1966003⟩]
theorem card_ord5_17 : Card 17 5 9486 4718 63000 126 115537226034818378 := by
  have hp : pageMix 17 5 9486 4718 63000 126 87 661498 ns_ord5_17=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord5_17_0 : Coverage 17 5 9486 4718 4718 4718 5 5 63000 126 115537226034818378 2228207 3924625 0 5 :=
  agree (xs:=[⟨9821,192,2599952,312336610656407,0⟩,⟨9902,178,2887727,334142879182949,0⟩,⟨9994,167,3177593,356451066481743,0⟩,⟨10073,157,3470898,379137852667290,0⟩,⟨10123,147,3768883,402141864904379,0⟩,⟨10309,144,3924624,426707610768059,0⟩]) (by decide +kernel)

theorem plan_ord5_17 : PlanB 17 5 :=
  ⟨9486,4718,63000,126,115537226034818378,card_ord5_17,pass_ord5_17_0⟩
end Aster71.Bevel

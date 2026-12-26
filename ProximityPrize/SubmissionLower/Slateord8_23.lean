import ProximityPrize.SubmissionLower.BevelPlans
import ProximityPrize.SubmissionLower.OrdinaryBank
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
private def ns_ord8_23 : List Node := [⟨182,857152⟩,⟨276,897363⟩,⟨409,967412⟩,⟨550,1050918⟩,⟨607,1055034⟩,⟨672,1070201⟩,⟨755,1101398⟩,⟨843,1144916⟩,⟨935,1198665⟩,⟨1049,1273676⟩,⟨1170,1380037⟩,⟨1373,1564195⟩,⟨1634,1805149⟩,⟨1963,2112487⟩,⟨2373,2498472⟩,⟨2932,3027478⟩,⟨3866,3914708⟩]
theorem card_ord8_23 : Card 23 8 5968 2900 17904 54 69916282900348410 := by
  have hp : pageMix 23 8 5968 2900 17904 54 114 841264 ns_ord8_23=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord8_23_0 : Coverage 23 8 5968 2900 2900 2900 8 8 17904 54 69916282900348410 3014633 5530153 0 8 :=
  agree (xs:=[⟨5998,79,3587997,67151760949376,0⟩,⟨6037,73,3976769,71499599149087,0⟩,⟨6120,70,4355344,75895458800387,0⟩,⟨6191,67,4735842,80303732894433,0⟩,⟨6251,64,5121273,84757271087371,0⟩,⟨6301,61,5515230,89301080557278,0⟩,⟨6223,54,5530152,94133575821917,0⟩]) (by decide +kernel)

theorem plan_ord8_23 : PlanB 23 8 :=
  ⟨5968,2900,17904,54,69916282900348410,card_ord8_23,pass_ord8_23_0⟩
end Aster71.Bevel

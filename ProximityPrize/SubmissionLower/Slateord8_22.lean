import ProximityPrize.SubmissionLower.BevelPlans
import ProximityPrize.SubmissionLower.OrdinaryBank
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
private def ns_ord8_22 : List Node := [⟨162,842363⟩,⟨227,866935⟩,⟨320,911581⟩,⟨430,971808⟩,⟨545,1040403⟩,⟨607,1045239⟩,⟨672,1061370⟩,⟨741,1087384⟩,⟨813,1121820⟩,⟨904,1173256⟩,⟨1000,1234606⟩,⟨1100,1304917⟩,⟨1279,1466651⟩,⟨1491,1661611⟩,⟨1740,1893309⟩,⟨2056,2189766⟩,⟨2449,2560592⟩,⟨2988,3071277⟩,⟨3866,3905745⟩]
theorem card_ord8_22 : Card 22 8 6093 2900 18279 55 69243466077425652 := by
  have hp : pageMix 22 8 6093 2900 18279 55 114 832670 ns_ord8_22=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord8_22_0 : Coverage 22 8 6093 2900 2900 2900 8 8 18279 55 69243466077425652 2883562 5351761 0 8 :=
  agree (xs:=[⟨6037,81,3382773,67283672663084,0⟩,⟨6093,76,3735247,71393685171236,0⟩,⟨6169,73,4071807,75415419499802,0⟩,⟨6233,70,4406659,79403661801467,0⟩,⟨6288,67,4747446,83454665572208,0⟩,⟨6361,65,5090054,87579015603463,0⟩,⟨6399,62,5351760,91752934211654,0⟩]) (by decide +kernel)

theorem plan_ord8_22 : PlanB 22 8 :=
  ⟨6093,2900,18279,55,69243466077425652,card_ord8_22,pass_ord8_22_0⟩
end Aster71.Bevel

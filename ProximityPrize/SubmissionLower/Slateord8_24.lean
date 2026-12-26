import ProximityPrize.SubmissionLower.BevelPlans
import ProximityPrize.SubmissionLower.OrdinaryBank
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
private def ns_ord8_24 : List Node := [⟨162,858264⟩,⟨235,885793⟩,⟨330,931677⟩,⟨441,992607⟩,⟨556,1061243⟩,⟨619,1066079⟩,⟨685,1082419⟩,⟨755,1108738⟩,⟨843,1151469⟩,⟨935,1204555⟩,⟨1016,1257330⟩,⟨1188,1408652⟩,⟨1392,1593191⟩,⟨1655,1835527⟩,⟨1963,2122790⟩,⟨2373,2508300⟩,⟨2932,3036899⟩,⟨3866,3923740⟩]
theorem card_ord8_24 : Card 24 8 5850 2900 17532 53 70648418191980624 := by
  have hp : pageMix 24 8 5850 2900 17532 53 114 849242 ns_ord8_24=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord8_24_0 : Coverage 24 8 5850 2900 2900 2900 8 8 17532 53 70648418191980624 3145704 5708545 0 8 :=
  agree (xs:=[⟨5945,77,3759962,66689801940608,0⟩,⟨5995,71,4201119,71483278349087,0⟩,⟨6062,67,4626796,76236770349467,0⟩,⟨6140,64,5056595,81075940571905,0⟩,⟨6206,61,5493460,85994166246902,0⟩,⟨6260,58,5708544,90985976783974,0⟩]) (by decide +kernel)

theorem plan_ord8_24 : PlanB 24 8 :=
  ⟨5850,2900,17532,53,70648418191980624,card_ord8_24,pass_ord8_24_0⟩
end Aster71.Bevel

import ProximityPrize.SubmissionLower.BevelPlans
import ProximityPrize.SubmissionLower.OrdinaryBank
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
private def ns_ord9_5 : List Node := [⟨194,925942⟩,⟨294,968414⟩,⟨428,1038524⟩,⟨596,1137679⟩,⟨684,1146912⟩,⟨789,1180250⟩,⟨902,1235180⟩,⟨1063,1364321⟩,⟨1284,1554550⟩,⟨1577,1817800⟩,⟨1956,2166990⟩,⟨2439,2618550⟩,⟨3118,3258982⟩,⟨4125,4214030⟩,⟨6000,5998555⟩]
theorem card_ord9_5 : Card 5 9 10400 4000 31200 52 243208403434116259 := by
  have hp : pageMix 5 9 10400 4000 31200 52 121 909607 ns_ord9_5=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord9_5_0 : Coverage 5 9 10400 4000 4000 4000 9 9 31200 52 243208403434116259 655355 2497489 0 9 :=
  agree (xs:=[⟨8725,145,1281682,263247475374254,0⟩,⟨8831,137,1495751,275101312064575,0⟩,⟨8933,134,1664827,284896909850675,0⟩,⟨9013,131,1811856,293379868471594,0⟩,⟨9079,128,1946363,301131529711468,0⟩,⟨9132,125,2068869,308201136934146,0⟩,⟨9213,125,2183550,314948645979412,0⟩,⟨9265,123,2294341,321341011090298,0⟩,⟨9297,120,2399577,327386702760451,0⟩,⟨9366,120,2497488,333358374782154,0⟩]) (by decide +kernel)

theorem plan_ord9_5 : PlanB 5 9 :=
  ⟨10400,4000,31200,52,243208403434116259,card_ord9_5,pass_ord9_5_0⟩
end Aster71.Bevel

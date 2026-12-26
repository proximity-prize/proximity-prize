import ProximityPrize.SubmissionLower.BevelPlans
import ProximityPrize.SubmissionLower.OrdinaryBank
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
private def ns_ord7_23 : List Node := [⟨115,641270⟩,⟨154,654528⟩,⟨205,677079⟩,⟨265,707603⟩,⟨340,749529⟩,⟨417,795753⟩,⟨456,798022⟩,⟨498,806954⟩,⟨542,821539⟩,⟨600,846977⟩,⟨661,879469⟩,⟨724,917642⟩,⟨791,962135⟩,⟨875,1022192⟩,⟨963,1088933⟩,⟨1055,1161833⟩,⟨1152,1241315⟩,⟨1270,1340746⟩,⟨1393,1446806⟩,⟨1523,1560924⟩,⟨1678,1699038⟩,⟨1882,1892877⟩,⟨2421,2406361⟩,⟨3383,3323866⟩]
theorem card_ord7_23 : Card 23 7 6032 2900 21112 72 54119075331394505 := by
  have hp : pageMix 23 7 6032 2900 21112 72 86 636258 ns_ord7_23=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord7_23_0 : Coverage 23 7 6032 2900 2900 2900 7 7 21112 72 54119075331394505 3014633 5351761 0 7 :=
  agree (xs:=[⟨6201,86,3615328,65750664262085,0⟩,⟨6235,79,4011626,70218127493838,0⟩,⟨6303,75,4384869,74589457010820,0⟩,⟨6378,72,4750293,78903075460779,0⟩,⟨6513,72,5080196,82999999786282,0⟩,⟨6621,72,5344118,86359488547030,0⟩,⟨6702,72,5351760,88904574722474,0⟩]) (by decide +kernel)

theorem plan_ord7_23 : PlanB 23 7 :=
  ⟨6032,2900,21112,72,54119075331394505,card_ord7_23,pass_ord7_23_0⟩
end Aster71.Bevel

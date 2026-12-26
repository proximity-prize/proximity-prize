import ProximityPrize.SubmissionLower.BevelPlans
import ProximityPrize.SubmissionLower.OrdinaryBank
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
private def ns_ord5_18 : List Node := [⟨136,697553⟩,⟨192,719230⟩,⟨264,754110⟩,⟨355,804080⟩,⟨451,861550⟩,⟨494,864397⟩,⟨540,874242⟩,⟨587,889876⟩,⟨646,915599⟩,⟨709,948763⟩,⟨774,987649⟩,⟨854,1040420⟩,⟨938,1100225⟩,⟨1026,1166510⟩,⟨1131,1249258⟩,⟨1255,1350800⟩,⟨1386,1461387⟩,⟨1538,1592831⟩,⟨1732,1764119⟩,⟨2027,2029745⟩]
theorem card_ord5_18 : Card 18 5 9780 4865 63000 126 135014648599000916 := by
  have hp : pageMix 18 5 9780 4865 63000 126 93 688770 ns_ord5_18=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord5_18_0 : Coverage 18 5 9780 4865 4865 4865 5 5 63000 126 135014648599000916 2359278 4103017 0 5 :=
  agree (xs:=[⟨10244,191,2806740,371607304851998,0⟩,⟨10238,171,3132385,398675871100271,0⟩,⟨10345,161,3446490,426297091259593,0⟩,⟨10568,158,3762609,454995390490608,0⟩,⟨10649,149,4087536,483462748342440,0⟩,⟨10392,126,4103016,513686173763205,0⟩]) (by decide +kernel)

theorem plan_ord5_18 : PlanB 18 5 :=
  ⟨9780,4865,63000,126,135014648599000916,card_ord5_18,pass_ord5_18_0⟩
end Aster71.Bevel

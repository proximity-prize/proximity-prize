import ProximityPrize.SubmissionLower.BevelPlans
import ProximityPrize.SubmissionLower.OrdinaryBank
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
private def ns_ord5_16 : List Node := [⟨123,646709⟩,⟨175,666412⟩,⟨242,698622⟩,⟨326,744560⟩,⟨419,800110⟩,⟨456,802290⟩,⟨498,810873⟩,⟨542,825160⟩,⟨598,849315⟩,⟨656,879678⟩,⟨717,916039⟩,⟨791,964742⟩,⟨869,1020182⟩,⟨951,1081878⟩,⟨1049,1159061⟩,⟨1165,1254028⟩,⟨1288,1357868⟩,⟨1445,1493812⟩,⟨1627,1654809⟩,⟨1904,1904574⟩]
theorem card_ord5_16 : Card 16 5 9464 4571 63000 140 100929876085762756 := by
  have hp : pageMix 16 5 9464 4571 63000 140 84 639464 ns_ord5_16=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord5_16_0 : Coverage 16 5 9464 4571 4571 4571 5 5 63000 140 100929876085762756 2097136 3746233 0 5 :=
  agree (xs:=[⟨9504,188,2371335,272565283419818,0⟩,⟨9660,182,2602707,289389373007949,0⟩,⟨9777,175,2826696,305566000456246,0⟩,⟨9816,164,3060463,321972288556522,0⟩,⟨9963,160,3300554,339483097110243,0⟩,⟨9981,150,3543533,356672191613665,0⟩,⟨10109,146,3746232,375019433905792,0⟩]) (by decide +kernel)

theorem plan_ord5_16 : PlanB 16 5 :=
  ⟨9464,4571,63000,140,100929876085762756,card_ord5_16,pass_ord5_16_0⟩
end Aster71.Bevel

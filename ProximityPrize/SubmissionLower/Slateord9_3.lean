import ProximityPrize.SubmissionLower.BevelPlans
import ProximityPrize.SubmissionLower.OrdinaryBank
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
private def ns_ord9_3 : List Node := [⟨194,904907⟩,⟨294,948165⟩,⟨428,1018988⟩,⟨581,1109623⟩,⟨684,1122866⟩,⟨789,1159481⟩,⟨921,1226335⟩,⟨1085,1360719⟩,⟨1355,1598240⟩,⟨1707,1919458⟩,⟨2191,2370146⟩,⟨2871,3010648⟩,⟨3921,4006209⟩,⟨6000,5985229⟩]
theorem card_ord9_3 : Card 3 9 10400 4000 31200 52 230178811303587276 := by
  have hp : pageMix 3 9 10400 4000 31200 52 121 887402 ns_ord9_3=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord9_3_0 : Coverage 3 9 10400 4000 4000 4000 9 9 31200 52 230178811303587276 393213 2140705 0 9 :=
  agree (xs:=[⟨8559,150,1039826,249316069029757,0⟩,⟨8674,141,1253202,261095858683291,0⟩,⟨8778,137,1425339,271004938776319,0⟩,⟨8867,134,1575671,279705647524741,0⟩,⟨8939,131,1709862,287465140421438,0⟩,⟨9030,131,1832844,294713746398401,0⟩,⟨9084,128,1951245,301512948886349,0⟩,⟨9140,126,2061379,307903125073684,0⟩,⟨9203,125,2140704,314083185316297,0⟩]) (by decide +kernel)

theorem plan_ord9_3 : PlanB 3 9 :=
  ⟨10400,4000,31200,52,230178811303587276,card_ord9_3,pass_ord9_3_0⟩
end Aster71.Bevel

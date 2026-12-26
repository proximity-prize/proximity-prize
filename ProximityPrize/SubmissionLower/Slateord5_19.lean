import ProximityPrize.SubmissionLower.BevelPlans
import ProximityPrize.SubmissionLower.OrdinaryBank
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
private def ns_ord5_19 : List Node := [⟨127,649277⟩,⟨181,670354⟩,⟨251,704559⟩,⟨332,749238⟩,⟨420,801923⟩,⟨459,804336⟩,⟨503,813731⟩,⟨558,832786⟩,⟨616,859433⟩,⟨677,892840⟩,⟨741,932347⟩,⟨819,985124⟩,⟨901,1044715⟩,⟨1000,1120802⟩,⟨1104,1204338⟩,⟨1227,1306627⟩,⟨1371,1429872⟩,⟨1538,1576178⟩,⟨1732,1749352⟩,⟨2027,2017146⟩]
theorem card_ord5_19 : Card 19 5 9780 4865 63000 126 134642792200232775 := by
  have hp : pageMix 19 5 9780 4865 63000 126 86 640924 ns_ord5_19=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord5_19_0 : Coverage 19 5 9780 4865 4865 4865 5 5 63000 126 134642792200232775 2490349 4281409 0 5 :=
  agree (xs:=[⟨10329,184,2997404,388533764349607,0⟩,⟨10357,166,3355488,418711061958818,0⟩,⟨10489,157,3698356,449019400761037,0⟩,⟨10587,148,4041936,479213396857698,0⟩,⟨10679,140,4281408,509926726031826,0⟩]) (by decide +kernel)

theorem plan_ord5_19 : PlanB 19 5 :=
  ⟨9780,4865,63000,126,134642792200232775,card_ord5_19,pass_ord5_19_0⟩
end Aster71.Bevel

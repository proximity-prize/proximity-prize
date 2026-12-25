import ProximityPrize.SubmissionLower.Arc119
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 24000000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
theorem sail5_14 : Page .std 14 5 9000 4039 58500 108 58821577703923026 := by
  refine run_page (i:=153) (x:=516431) (xs:=[
    ⟨165,517186⟩,
    ⟨203,526960⟩,
    ⟨266,554910⟩,
    ⟨355,604718⟩,
    ⟨468,676528⟩,
    ⟨607,773049⟩,
    ⟨772,895865⟩,
    ⟨961,1044428⟩,
    ⟨1176,1220637⟩,
    ⟨1416,1423579⟩,
    ⟨1682,1653725⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel
theorem sail5_14blk0 : Coverage 14 5 9000 4039 58500 108 58821577703923026 1834994 3390190 :=
  agree (xs:=[
    ⟨8651,183,1940954,168989491865652⟩,
    ⟨8731,181,2041235,173947504431295⟩,
    ⟨8808,177,2165356,179990652352110⟩,
    ⟨8840,170,2289326,185962210842980⟩,
    ⟨8939,168,2421504,192470995316144⟩,
    ⟨9024,165,2557487,199147309681519⟩,
    ⟨9079,160,2699338,206023492080508⟩,
    ⟨9176,158,2842741,213109211502128⟩,
    ⟨9171,150,2989951,220131584541629⟩,
    ⟨9281,149,3141049,227613133661575⟩,
    ⟨9355,146,3295941,235207179030412⟩,
    ⟨8701,108,3390189,239177400651605⟩]) sail5_14 (by decide +kernel)
theorem sail5_14Plan : ModePlan .std 14 5 :=
  assemble sail5_14 sail5_14blk0
end Aster71.Swell
end

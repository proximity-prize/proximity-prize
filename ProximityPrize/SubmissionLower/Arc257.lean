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
theorem sail8_3 : Page .std 3 8 7000 2542 31500 77 32654070271729474 := by
  refine run_page (i:=193) (x:=645192) (xs:=[
    ⟨219,648028⟩,
    ⟨298,675906⟩,
    ⟨430,746423⟩,
    ⟨615,864420⟩,
    ⟨853,1033935⟩,
    ⟨1143,1257708⟩,
    ⟨1487,1538883⟩,
    ⟨1883,1879489⟩,
    ⟨2332,2294690⟩,
    ⟨2834,2758959⟩,
    ⟨3389,3272278⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_3blk0 : Coverage 3 8 7000 2542 31500 77 32654070271729474 393213 1962742 :=
  agree (xs:=[
    ⟨5739,105,961687,41519819150465⟩,
    ⟨5839,101,1176190,43681071713592⟩,
    ⟨5905,98,1332222,45259951263295⟩,
    ⟨5961,96,1463678,46595920802114⟩,
    ⟨6006,94,1580010,47774716955682⟩,
    ⟨6041,92,1682158,48814383414851⟩,
    ⟨6079,91,1774657,49763463659425⟩,
    ⟨6113,90,1861346,50647484021947⟩,
    ⟨6142,89,1940048,51453836465721⟩,
    ⟨6019,77,1962741,51637872076481⟩]) sail8_3 (by decide +kernel)
theorem sail8_3Plan : ModePlan .std 3 8 :=
  assemble sail8_3 sail8_3blk0
end Aster71.Swell
end

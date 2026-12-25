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
theorem sail9_4 : Page .std 4 9 7000 2549 31500 62 44347848242198196 := by
  refine run_page (i:=244) (x:=808645) (xs:=[
    ⟨273,811503⟩,
    ⟨362,840939⟩,
    ⟨510,917114⟩,
    ⟨717,1045681⟩,
    ⟨983,1230776⟩,
    ⟨1308,1477902⟩,
    ⟨1693,1833170⟩,
    ⟨2137,2243355⟩,
    ⟨2639,2707377⟩,
    ⟨3201,3227007⟩,
    ⟨3823,3802204⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail9_4blk0 : Coverage 4 9 7000 2549 31500 62 44347848242198196 524284 2319604 :=
  agree (xs:=[
    ⟨5811,93,1228567,48409456205100⟩,
    ⟨5889,87,1473717,50821711409971⟩,
    ⟨5962,85,1660550,52744892059388⟩,
    ⟨6016,83,1815920,54338864848046⟩,
    ⟨6071,82,1956606,55787932750164⟩,
    ⟨6104,80,2078781,57039619325551⟩,
    ⟨6155,80,2191127,58210359605661⟩,
    ⟨6190,79,2297171,59299160224487⟩,
    ⟨5975,62,2319603,59435826695496⟩]) sail9_4 (by decide +kernel)
theorem sail9_4Plan : ModePlan .std 4 9 :=
  assemble sail9_4 sail9_4blk0
end Aster71.Swell
end

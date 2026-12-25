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
theorem sail6_14 : Page 14 6 9611 4133 46160 128 145667027555265586 := by
  refine run_page (i:=247) (x:=777201) (xs:=[
    ⟨267,778563⟩,
    ⟨327,793272⟩,
    ⟨426,834425⟩,
    ⟨565,907335⟩,
    ⟨743,1013606⟩,
    ⟨961,1156058⟩,
    ⟨1219,1336898⟩,
    ⟨1516,1556846⟩,
    ⟨1853,1817161⟩,
    ⟨2230,2117704⟩,
    ⟨2647,2457925⟩,
    ⟨3103,2836288⟩,
    ⟨3598,3260145⟩,
    ⟨4133,3727144⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_14blk0 : Coverage 14 6 9611 4133 46160 128 145667027555265586 1834994 3568801 :=
  agree (xs:=[
    ⟨9046,171,2024300,223336093909715⟩,
    ⟨9116,166,2161122,231029483374596⟩,
    ⟨9175,161,2294272,238517362036273⟩,
    ⟨9222,156,2422265,245728786393768⟩,
    ⟨9348,157,2548935,253111595394664⟩,
    ⟨9387,152,2679266,260411283038567⟩,
    ⟨9437,148,2812344,267922958257149⟩,
    ⟨9479,144,2942918,275314593938014⟩,
    ⟨9587,144,3075825,282991907428431⟩,
    ⟨9624,140,3211251,290615749313170⟩,
    ⟨9676,137,3349329,298441814855713⟩,
    ⟨9705,133,3489341,306341362161709⟩,
    ⟨9785,134,3568800,310979131200559⟩]) sail6_14 (by decide +kernel)
theorem sailPlan6_14 : Plan 14 6 :=
  assemble sail6_14 sail6_14blk0
end Aster71.Swell
end

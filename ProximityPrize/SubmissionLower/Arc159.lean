import ProximityPrize.SubmissionLower.Arc119
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 46000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical

theorem sail6_17 : Page 17 6 8376 3918 31000 118 130659948666373026 := by
  refine run_page (i:=264) (x:=868569) (xs:=[
    ⟨270,868705⟩,
    ⟨288,870490⟩,
    ⟨317,876681⟩,
    ⟨358,890124⟩,
    ⟨411,912615⟩,
    ⟨475,944536⟩,
    ⟨551,986792⟩,
    ⟨639,1039764⟩,
    ⟨738,1103174⟩,
    ⟨849,1178022⟩,
    ⟨972,1264724⟩,
    ⟨1106,1362912⟩,
    ⟨1253,1474364⟩,
    ⟨1410,1597003⟩,
    ⟨1580,1733285⟩,
    ⟨1761,1881674⟩,
    ⟨1954,2042968⟩,
    ⟨2159,2217120⟩,
    ⟨2375,2403179⟩,
    ⟨2603,2601889⟩,
    ⟨2843,2814239⟩,
    ⟨3094,3048594⟩,
    ⟨3357,3294168⟩,
    ⟨3632,3550959⟩,
    ⟨3918,3818032⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem sail6_17blk0 : Coverage 17 6 8376 3918 31000 118 130659948666373026 2228207 4103684 :=
  agree (xs:=[
    ⟨8227,147,2468152,171429791561884⟩,
    ⟨8264,138,2678520,179737707369327⟩,
    ⟨8364,134,2891450,188441101579162⟩,
    ⟨8477,131,3110980,197461634759222⟩,
    ⟨8583,128,3331039,206526452430403⟩,
    ⟨8585,120,3557353,215496111972929⟩,
    ⟨8701,118,3791859,225162110586395⟩,
    ⟨8851,118,4016760,234696650451979⟩,
    ⟨8909,118,4103683,238424422146311⟩]) sail6_17 (by decide +kernel)

theorem sailPlan6_17 : Plan 17 6 :=
  assemble sail6_17 sail6_17blk0

end Aster71.Swell
end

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
theorem sail5_15 : Page 15 5 9464 4424 63000 140 81703116054460479 := by
  refine run_page (i:=173) (x:=559400) (xs:=[
    ⟨187,560366⟩,
    ⟨229,570788⟩,
    ⟨298,599716⟩,
    ⟨394,650283⟩,
    ⟨519,725042⟩,
    ⟨670,823742⟩,
    ⟨850,949871⟩,
    ⟨1057,1103184⟩,
    ⟨1291,1284094⟩,
    ⟨1554,1494141⟩,
    ⟨1843,1730578⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel
theorem sail5_15blk0 : Coverage 15 5 9464 4424 63000 140 81703116054460479 1966065 3569001 :=
  agree (xs:=[
    ⟨9473,193,2282591,248289519002731⟩,
    ⟨9510,179,2500493,262204160630094⟩,
    ⟨9635,173,2716547,276539563543016⟩,
    ⟨9760,168,2930310,290802171164969⟩,
    ⟨9872,163,3142961,304986497699039⟩,
    ⟨9880,153,3359396,318991370990461⟩,
    ⟨9980,149,3569000,332948152842070⟩]) sail5_15 (by decide +kernel)
theorem sailPlan5_15 : Plan 15 5 :=
  assemble sail5_15 sail5_15blk0
end Aster71.Swell
end

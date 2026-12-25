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
theorem sail6_16 : Page 16 6 8376 3805 31000 118 104705179419298068 := by
  refine run_page (i:=214) (x:=679384) (xs:=[
    ⟨244,682522⟩,
    ⟨333,712488⟩,
    ⟨482,788244⟩,
    ⟨689,913964⟩,
    ⟨956,1095150⟩,
    ⟨1283,1335624⟩,
    ⟨1669,1636230⟩,
    ⟨2114,1996599⟩,
    ⟨2618,2415482⟩,
    ⟨3182,2895632⟩,
    ⟨3805,3443193⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_16blk0 : Coverage 16 6 8376 3805 31000 118 104705179419298068 2097136 3925901 :=
  agree (xs:=[
    ⟨8163,146,2408275,158792423834320⟩,
    ⟨8265,141,2622924,166889583526065⟩,
    ⟨8297,133,2824960,174333750854013⟩,
    ⟨8382,129,3030018,182071877508196⟩,
    ⟨8477,126,3236199,189909689514806⟩,
    ⟨8566,123,3443721,197795851169905⟩,
    ⟨8649,120,3652686,205730194694725⟩,
    ⟨8744,118,3857332,213595121146886⟩,
    ⟨8790,118,3925900,216301160654330⟩]) sail6_16 (by decide +kernel)
theorem sailPlan6_16 : Plan 16 6 :=
  assemble sail6_16 sail6_16blk0
end Aster71.Swell
end

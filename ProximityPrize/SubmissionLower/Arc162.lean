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
theorem sail6_18 : Page 18 6 8376 4041 31000 118 149749221777149027 := by
  refine run_page (i:=275) (x:=910160) (xs:=[
    ⟨510,997653⟩,
    ⟨745,1140109⟩,
    ⟨981,1302432⟩,
    ⟨1216,1476410⟩,
    ⟨1451,1659430⟩,
    ⟨1687,1850155⟩,
    ⟨1922,2045408⟩,
    ⟨2158,2245682⟩,
    ⟨2393,2448410⟩,
    ⟨2628,2653772⟩,
    ⟨2864,2866177⟩,
    ⟨3099,3086990⟩,
    ⟨3334,3307818⟩,
    ⟨3570,3529597⟩,
    ⟨3805,3750445⟩,
    ⟨4041,3972239⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_18blk0 : Coverage 18 6 8376 4041 31000 118 149749221777149027 2359278 4283041 :=
  agree (xs:=[
    ⟨8463,146,2774807,196903055400476⟩,
    ⟨8475,133,3064584,209014063438881⟩,
    ⟨8617,129,3355270,221943098187845⟩,
    ⟨8705,123,3646564,234723841694035⟩,
    ⟨8820,119,3940720,247788016828816⟩,
    ⟨8987,118,4224678,260771087373934⟩,
    ⟨9148,118,4466124,272189377772767⟩]) sail6_18 (by decide +kernel)
theorem sailPlan6_18 : Plan 18 6 :=
  assemble sail6_18 sail6_18blk0
end Aster71.Swell
end

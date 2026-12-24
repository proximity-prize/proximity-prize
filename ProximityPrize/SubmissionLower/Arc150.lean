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
theorem sail5_15 : Page 15 5 9464 4424 63000 140 92979777870190650 := by
  refine run_page (i:=203) (x:=689438) (xs:=[
    ⟨305,718472⟩,
    ⟨408,771826⟩,
    ⟨510,833418⟩,
    ⟨613,900902⟩,
    ⟨715,971593⟩,
    ⟨818,1046115⟩,
    ⟨920,1122514⟩,
    ⟨1023,1201893⟩,
    ⟨1125,1282396⟩,
    ⟨1228,1365340⟩,
    ⟨1330,1448893⟩,
    ⟨1433,1534506⟩,
    ⟨1535,1620359⟩,
    ⟨1638,1707999⟩,
    ⟨1740,1795610⟩,
    ⟨1843,1884809⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel
theorem sail5_15blk0 : Coverage 15 5 9464 4424 63000 140 92979777870190650 1966065 3569201 :=
  agree (xs:=[
    ⟨9424,192,2249836,245872348576163⟩,
    ⟨9547,185,2454305,259456082144600⟩,
    ⟨9590,174,2655404,272446304626833⟩,
    ⟨9657,166,2856477,285632639098167⟩,
    ⟨9783,162,3065688,299569926224528⟩,
    ⟨9863,156,3275595,313480625971340⟩,
    ⟨10013,154,3491175,327988198639606⟩,
    ⟨10136,151,3705427,342447696754710⟩]) sail5_15 (by decide +kernel)
theorem sailPlan5_15 : Plan 15 5 :=
  assemble sail5_15 sail5_15blk0
end Aster71.Swell
end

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
theorem sail6_18 : Page 18 6 8376 4041 31000 106 132973524821895970 := by
  refine run_page (i:=225) (x:=707799) (xs:=[
    ⟨245,709295⟩,
    ⟨303,724238⟩,
    ⟨401,766241⟩,
    ⟨537,839127⟩,
    ⟨712,945462⟩,
    ⟨926,1087592⟩,
    ⟨1179,1267607⟩,
    ⟨1472,1487518⟩,
    ⟨1803,1746137⟩,
    ⟨2172,2043053⟩,
    ⟨2581,2379227⟩,
    ⟨3029,2763652⟩,
    ⟨3516,3188737⟩,
    ⟨4041,3647011⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_18blk0 : Coverage 18 6 8376 4041 31000 106 132973524821895970 2359278 4282561 :=
  agree (xs:=[
    ⟨8492,146,2808878,198571868507660⟩,
    ⟨8515,133,3116605,211430767326839⟩,
    ⟨8660,129,3412987,224668956053802⟩,
    ⟨8752,123,3712815,237804184031966⟩,
    ⟨8804,116,4017090,251028062483100⟩,
    ⟨8930,114,4282560,262979382297794⟩]) sail6_18 (by decide +kernel)
theorem sailPlan6_18 : Plan 18 6 :=
  assemble sail6_18 sail6_18blk0
end Aster71.Swell
end

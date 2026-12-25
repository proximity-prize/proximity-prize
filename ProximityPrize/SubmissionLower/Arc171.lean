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
theorem sail5_18 : Page 18 5 9464 4865 63000 126 122859738274425050 := by
  refine run_page (i:=195) (x:=628997) (xs:=[
    ⟨201,629187⟩,
    ⟨218,631230⟩,
    ⟨246,638050⟩,
    ⟨286,652373⟩,
    ⟨337,675138⟩,
    ⟨399,706800⟩,
    ⟨473,748219⟩,
    ⟨557,798578⟩,
    ⟨653,859435⟩,
    ⟨761,931268⟩,
    ⟨880,1013804⟩,
    ⟨1010,1107312⟩,
    ⟨1151,1211977⟩,
    ⟨1304,1328659⟩,
    ⟨1468,1456635⟩,
    ⟨1643,1595849⟩,
    ⟨1830,1747022⟩,
    ⟨2027,1908421⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel
theorem sail5_18blk0 : Coverage 18 5 9464 4865 63000 126 122859738274425050 2359278 4104351 :=
  agree (xs:=[
    ⟨10054,187,2910530,359534794950081⟩,
    ⟨10052,165,3300392,390219935177204⟩,
    ⟨10058,149,3664626,420028022899916⟩,
    ⟨10054,136,4011650,448963957114087⟩,
    ⟨10056,133,4104350,456782449075599⟩]) sail5_18 (by decide +kernel)
theorem sailPlan5_18 : Plan 18 5 :=
  assemble sail5_18 sail5_18blk0
end Aster71.Swell
end

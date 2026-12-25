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
theorem sail8_4 : Page 4 8 5404 1880 16000 60 9697984084351153 := by
  refine run_page (i:=130) (x:=410455) (xs:=[
    ⟨150,412722⟩,
    ⟨209,433487⟩,
    ⟨307,484602⟩,
    ⟨445,570189⟩,
    ⟨621,691993⟩,
    ⟨837,853592⟩,
    ⟨1093,1055765⟩,
    ⟨1387,1296413⟩,
    ⟨1721,1583125⟩,
    ⟨2094,1910934⟩,
    ⟨2506,2273041⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_4blk0 : Coverage 4 8 5404 1880 16000 60 9697984084351153 524284 2141401 :=
  agree (xs:=[
    ⟨4490,77,1151396,14303884520593⟩,
    ⟨4548,73,1356061,14934569036269⟩,
    ⟨4592,71,1504098,15408552448456⟩,
    ⟨4622,69,1624904,15794485873553⟩,
    ⟨4654,68,1731900,16139177433643⟩,
    ⟨4689,68,1822418,16436791000487⟩,
    ⟨4709,67,1902400,16693988307007⟩,
    ⟨4714,65,1975004,16925537986472⟩,
    ⟨4739,65,2042598,17144752362816⟩,
    ⟨4762,65,2104785,17347627745624⟩,
    ⟨4739,62,2141400,17462800181688⟩]) sail8_4 (by decide +kernel)
theorem sailPlan8_4 : Plan 4 8 :=
  assemble sail8_4 sail8_4blk0
end Aster71.Swell
end

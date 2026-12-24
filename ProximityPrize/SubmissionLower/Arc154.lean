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
theorem sail5_16 : Page 16 5 9464 4571 63000 140 106451529206710820 := by
  refine run_page (i:=210) (x:=712876) (xs:=[
    ⟨315,742701⟩,
    ⟨421,797528⟩,
    ⟨527,861493⟩,
    ⟨633,930915⟩,
    ⟨739,1004358⟩,
    ⟨845,1081037⟩,
    ⟨951,1160419⟩,
    ⟨1057,1242101⟩,
    ⟨1162,1324956⟩,
    ⟨1268,1410294⟩,
    ⟨1374,1497106⟩,
    ⟨1480,1585198⟩,
    ⟨1586,1674405⟩,
    ⟨1692,1764587⟩,
    ⟨1798,1855624⟩,
    ⟨1904,1947413⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel
theorem sail5_16blk0 : Coverage 16 5 9464 4571 63000 140 106451529206710820 2097136 3747661 :=
  agree (xs:=[
    ⟨9604,189,2455865,278787663963228⟩,
    ⟨9686,176,2722397,297554042912217⟩,
    ⟨9823,169,2980264,316190491652394⟩,
    ⟨9887,159,3240877,334644885305932⟩,
    ⟨10064,156,3504904,354029932198599⟩,
    ⟨10210,152,3768069,373309099637416⟩]) sail5_16 (by decide +kernel)
theorem sailPlan5_16 : Plan 16 5 :=
  assemble sail5_16 sail5_16blk0
end Aster71.Swell
end

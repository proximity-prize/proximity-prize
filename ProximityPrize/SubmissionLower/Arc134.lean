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
theorem sail8_7 : Page 7 8 5404 1940 16000 60 12653645208598667 := by
  refine run_page (i:=160) (x:=524845) (xs:=[
    ⟨311,583807⟩,
    ⟨463,678548⟩,
    ⟨614,785020⟩,
    ⟨766,900199⟩,
    ⟨918,1021160⟩,
    ⟨1069,1145578⟩,
    ⟨1221,1274054⟩,
    ⟨1373,1405018⟩,
    ⟨1524,1545510⟩,
    ⟨1676,1688305⟩,
    ⟨1827,1830177⟩,
    ⟨1979,1973000⟩,
    ⟨2131,2115833⟩,
    ⟨2282,2257733⟩,
    ⟨2434,2400579⟩,
    ⟨2586,2543429⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_7blk0 : Coverage 7 8 5404 1940 16000 60 12653645208598667 917497 2504334 :=
  agree (xs:=[
    ⟨4599,75,1444647,16127853372003⟩,
    ⟨4649,72,1628196,16759099113305⟩,
    ⟨4686,70,1768396,17245878594559⟩,
    ⟨4720,69,1881016,17644315463517⟩,
    ⟨4747,68,1978796,17987593412164⟩,
    ⟨4770,67,2068955,18303044422424⟩,
    ⟨4787,66,2145823,18574311711313⟩,
    ⟨4800,65,2214204,18814517494614⟩,
    ⟨4810,64,2276454,19034441338586⟩,
    ⟨4833,64,2339601,19255571354830⟩,
    ⟨4855,64,2400003,19468781436172⟩,
    ⟨4875,64,2454914,19664112176357⟩,
    ⟨4893,64,2504333,19840684137171⟩]) sail8_7 (by decide +kernel)
theorem sail8_7blk13 : Coverage 7 8 5404 1940 16000 60 12653645208598667 2504334 2676901 :=
  agree (xs:=[
    ⟨4896,63,2552569,20008114785343⟩,
    ⟨4913,63,2599973,20176189540285⟩,
    ⟨4898,61,2642196,20323964878388⟩,
    ⟨4928,62,2684485,20474171420514⟩]) sail8_7 (by decide +kernel)
theorem sailPlan8_7 : Plan 7 8 :=
  assemble sail8_7 (Coverage.join sail8_7blk0 sail8_7blk13)
end Aster71.Swell
end

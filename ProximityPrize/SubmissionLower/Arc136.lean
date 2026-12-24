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
theorem sail8_8 : Page 8 8 5404 1960 16000 60 13342717112387184 := by
  refine run_page (i:=162) (x:=532571) (xs:=[
    ⟨315,591992⟩,
    ⟨468,687216⟩,
    ⟨621,794976⟩,
    ⟨774,910800⟩,
    ⟨927,1032437⟩,
    ⟨1081,1159231⟩,
    ⟨1234,1288478⟩,
    ⟨1387,1420229⟩,
    ⟨1540,1563819⟩,
    ⟨1693,1707550⟩,
    ⟨1847,1852238⟩,
    ⟨2000,1995999⟩,
    ⟨2153,2139770⟩,
    ⟨2306,2283548⟩,
    ⟨2459,2427332⟩,
    ⟨2613,2572061⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_8blk0 : Coverage 8 8 5404 1960 16000 60 13342717112387184 1048568 2632695 :=
  agree (xs:=[
    ⟨4653,75,1573172,16908851375790⟩,
    ⟨4687,71,1747476,17508814266511⟩,
    ⟨4720,69,1882889,17993633855701⟩,
    ⟨4764,69,1995064,18405563891498⟩,
    ⟨4778,67,2091877,18751093741860⟩,
    ⟨4799,66,2179742,19068125361660⟩,
    ⟨4830,66,2262313,19368283312733⟩,
    ⟨4844,65,2335164,19632880815139⟩,
    ⟨4854,64,2399274,19865001585189⟩,
    ⟨4877,64,2462421,20094253638054⟩,
    ⟨4884,63,2521156,20305692818014⟩,
    ⟨4905,63,2579713,20518340337425⟩,
    ⟨4924,63,2632694,20711615428679⟩]) sail8_8 (by decide +kernel)
theorem sail8_8blk13 : Coverage 8 8 5404 1960 16000 60 13342717112387184 2632695 2855361 :=
  agree (xs:=[
    ⟨4942,63,2682885,20895482776101⟩,
    ⟨4944,62,2731888,21069812973835⟩,
    ⟨4961,62,2780044,21244880376491⟩,
    ⟨4960,61,2822770,21400779544887⟩,
    ⟨4959,60,2866896,21557190246546⟩]) sail8_8 (by decide +kernel)
theorem sailPlan8_8 : Plan 8 8 :=
  assemble sail8_8 (Coverage.join sail8_8blk0 sail8_8blk13)
end Aster71.Swell
end

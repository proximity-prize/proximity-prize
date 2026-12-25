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
theorem sail5_14 : Page 14 5 9464 4277 63000 140 70976165449757669 := by
  refine run_page (i:=166) (x:=537738) (xs:=[
    ⟨180,538707⟩,
    ⟨220,548665⟩,
    ⟨287,576787⟩,
    ⟨380,625855⟩,
    ⟨500,697700⟩,
    ⟨647,793886⟩,
    ⟨821,915958⟩,
    ⟨1021,1064243⟩,
    ⟨1248,1239909⟩,
    ⟨1502,1442934⟩,
    ⟨1782,1672160⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel
theorem sail5_14blk0 : Coverage 14 5 9464 4277 63000 140 70976165449757669 1834994 3390551 :=
  agree (xs:=[
    ⟨9274,196,2066183,217590532648106⟩,
    ⟨9362,189,2226701,227259233998667⟩,
    ⟨9436,182,2385848,236832636410647⟩,
    ⟨9514,176,2546969,246564532477391⟩,
    ⟨9599,171,2710574,256494063098745⟩,
    ⟨9661,165,2876909,266527036198061⟩,
    ⟨9732,160,3046421,276800208029626⟩,
    ⟨9796,155,3218791,287249342934657⟩,
    ⟨9870,151,3390550,297745549075202⟩]) sail5_14 (by decide +kernel)
theorem sailPlan5_14 : Plan 14 5 :=
  assemble sail5_14 sail5_14blk0
end Aster71.Swell
end

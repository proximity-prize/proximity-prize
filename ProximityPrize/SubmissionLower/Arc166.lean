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
theorem sail7_19 : Page 19 7 6485 2918 24000 67 59454901119705619 := by
  refine run_page (i:=274) (x:=886013) (xs:=[
    ⟨469,952538⟩,
    ⟨665,1065966⟩,
    ⟨860,1195363⟩,
    ⟨1056,1335902⟩,
    ⟨1252,1484192⟩,
    ⟨1447,1646455⟩,
    ⟨1643,1829954⟩,
    ⟨1839,2013642⟩,
    ⟨2034,2196517⟩,
    ⟨2230,2380417⟩,
    ⟨2425,2563443⟩,
    ⟨2621,2747454⟩,
    ⟨2817,2931502⟩,
    ⟨3012,3114639⟩,
    ⟨3208,3298738⟩,
    ⟨3404,3482856⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_19blk0 : Coverage 19 7 6485 2918 24000 67 59454901119705619 2490349 4639961 :=
  agree (xs:=[
    ⟨6375,96,2944619,66937420320084⟩,
    ⟨6413,90,3216416,70429359643555⟩,
    ⟨6463,86,3469039,73741680812439⟩,
    ⟨6541,84,3715542,77034806738446⟩,
    ⟨6567,80,3958649,80215460916675⟩,
    ⟨6630,78,4202384,83459993478955⟩,
    ⟨6689,76,4449510,86744591437579⟩,
    ⟨6744,74,4700298,90076395984067⟩]) sail7_19 (by decide +kernel)
theorem sailPlan7_19 : Plan 19 7 :=
  assemble sail7_19 sail7_19blk0
end Aster71.Swell
end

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
theorem sail7_17 : Page 17 7 6485 2765 24000 67 41355391925515544 := by
  refine run_page (i:=205) (x:=635680) (xs:=[
    ⟨221,636716⟩,
    ⟨267,647477⟩,
    ⟨344,678486⟩,
    ⟨452,734055⟩,
    ⟨591,815966⟩,
    ⟨760,925258⟩,
    ⟨960,1064173⟩,
    ⟨1192,1234646⟩,
    ⟨1454,1435711⟩,
    ⟨1746,1674473⟩,
    ⟨2070,1957102⟩,
    ⟨2424,2265979⟩,
    ⟨2809,2601958⟩,
    ⟨3225,2965028⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_17blk0 : Coverage 17 7 6485 2765 24000 67 41355391925515544 2228207 4282561 :=
  agree (xs:=[
    ⟨6229,97,2644293,56285339291884⟩,
    ⟨6253,91,2866386,58734289379444⟩,
    ⟨6304,88,3066854,61030270944580⟩,
    ⟨6362,86,3257405,63231621938861⟩,
    ⟨6412,84,3440130,65339941259833⟩,
    ⟨6456,82,3618760,67399186651941⟩,
    ⟨6495,80,3795198,69431939891592⟩,
    ⟨6553,79,3972599,71491819501603⟩,
    ⟨6585,77,4148881,73519476475719⟩,
    ⟨6595,75,4282560,75051519388276⟩]) sail7_17 (by decide +kernel)
theorem sailPlan7_17 : Plan 17 7 :=
  assemble sail7_17 sail7_17blk0
end Aster71.Swell
end

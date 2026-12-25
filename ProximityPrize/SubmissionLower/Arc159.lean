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
theorem sail6_17 : Page 17 6 8376 3918 31000 118 116677429799873494 := by
  refine run_page (i:=215) (x:=678279) (xs:=[
    ⟨234,679635⟩,
    ⟨291,694332⟩,
    ⟨386,735245⟩,
    ⟨518,806224⟩,
    ⟨688,909814⟩,
    ⟨896,1048329⟩,
    ⟨1141,1223072⟩,
    ⟨1425,1436662⟩,
    ⟨1746,1687892⟩,
    ⟨2105,1977166⟩,
    ⟨2502,2303849⟩,
    ⟨2936,2666395⟩,
    ⟨3408,3073655⟩,
    ⟨3918,3518844⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_17blk0 : Coverage 17 6 8376 3918 31000 118 116677429799873494 2228207 4104121 :=
  agree (xs:=[
    ⟨8330,147,2593374,176775720376295⟩,
    ⟨8412,139,2848789,186945239020282⟩,
    ⟨8467,131,3098664,196896379101439⟩,
    ⟨8592,128,3344734,207050875935420⟩,
    ⟨8629,121,3593480,217005646499995⟩,
    ⟨8737,118,3847212,227422922999553⟩,
    ⟨8895,118,4084132,237522980329867⟩,
    ⟨8909,118,4104120,238424422146311⟩]) sail6_17 (by decide +kernel)
theorem sailPlan6_17 : Plan 17 6 :=
  assemble sail6_17 sail6_17blk0
end Aster71.Swell
end

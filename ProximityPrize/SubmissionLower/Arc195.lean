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
theorem sail6_14 : Page 14 6 9611 4133 46160 128 148236230931599702 := by
  refine run_page (i:=257) (x:=813028) (xs:=[
    ⟨290,816289⟩,
    ⟨386,847041⟩,
    ⟨546,925790⟩,
    ⟨770,1058554⟩,
    ⟨1058,1249791⟩,
    ⟨1411,1504390⟩,
    ⟨1827,1823137⟩,
    ⟨2308,2207722⟩,
    ⟨2852,2655513⟩,
    ⟨3461,3172239⟩,
    ⟨4133,3762840⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_14blk0 : Coverage 14 6 9611 4133 46160 128 148236230931599702 1834994 3569001 :=
  agree (xs:=[
    ⟨9060,171,2039341,224189187410155⟩,
    ⟨9133,166,2179823,232091674769770⟩,
    ⟨9195,161,2316860,239798023937733⟩,
    ⟨9259,157,2448997,247286483299742⟩,
    ⟨9299,152,2577232,254506390438026⟩,
    ⟨9412,152,2709028,262110707208851⟩,
    ⟨9464,148,2845304,269787940049127⟩,
    ⟨9510,144,2981714,277495440016107⟩,
    ⟨9549,140,3117004,285150430829689⟩,
    ⟨9677,141,3255576,293191381722298⟩,
    ⟨9712,137,3396573,301124816828311⟩,
    ⟨9742,133,3539329,309181484416008⟩,
    ⟨9785,134,3569000,310979131200559⟩]) sail6_14 (by decide +kernel)
theorem sailPlan6_14 : Plan 14 6 :=
  assemble sail6_14 sail6_14blk0
end Aster71.Swell
end

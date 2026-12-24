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
theorem sail6_19 : Page 19 6 8376 4171 31000 118 171021342026029145 := by
  refine run_page (i:=287) (x:=948899) (xs:=[
    ⟨529,1038470⟩,
    ⟨772,1185340⟩,
    ⟨1015,1352087⟩,
    ⟨1258,1531607⟩,
    ⟨1500,1719716⟩,
    ⟨1743,1915745⟩,
    ⟨1986,2117321⟩,
    ⟨2229,2323244⟩,
    ⟨2471,2531743⟩,
    ⟨2714,2743857⟩,
    ⟨2957,2968568⟩,
    ⟨3200,3196892⟩,
    ⟨3442,3424291⟩,
    ⟨3685,3652643⟩,
    ⟨3928,3881005⟩,
    ⟨4171,4109374⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_19blk0 : Coverage 19 6 8376 4171 31000 118 171021342026029145 2490349 4461501 :=
  agree (xs:=[
    ⟨8592,144,2973406,220414099367697⟩,
    ⟨8612,130,3323485,236275376109412⟩,
    ⟨8781,126,3667133,252965773941967⟩,
    ⟨8848,118,4017326,269416556135644⟩,
    ⟨9073,118,4354750,286363031118113⟩,
    ⟨9266,118,4644185,301240439014729⟩]) sail6_19 (by decide +kernel)
theorem sailPlan6_19 : Plan 19 6 :=
  assemble sail6_19 sail6_19blk0
end Aster71.Swell
end

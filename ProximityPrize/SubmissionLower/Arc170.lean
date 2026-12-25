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
theorem sail6_20 : Page 20 6 8376 4306 31000 106 176400935709282792 := by
  refine run_page (i:=254) (x:=803786) (xs:=[
    ⟨267,804314⟩,
    ⟨305,810915⟩,
    ⟨367,831354⟩,
    ⟨455,870807⟩,
    ⟨567,930109⟩,
    ⟨705,1011307⟩,
    ⟨867,1114330⟩,
    ⟨1055,1241590⟩,
    ⟨1267,1392704⟩,
    ⟨1505,1569733⟩,
    ⟨1768,1772255⟩,
    ⟨2055,1999444⟩,
    ⟨2368,2252669⟩,
    ⟨2706,2532018⟩,
    ⟨3068,2850111⟩,
    ⟨3456,3191079⟩,
    ⟨3869,3554037⟩,
    ⟨4306,3938105⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_20blk0 : Coverage 20 6 8376 4306 31000 106 176400935709282792 2621420 4639701 :=
  agree (xs:=[
    ⟨8736,141,3218517,249070115485414⟩,
    ⟨8833,129,3653136,270936596421635⟩,
    ⟨8910,119,4076017,292393740758923⟩,
    ⟨8964,110,4497160,313853780611661⟩,
    ⟨8974,107,4639700,321132423437711⟩]) sail6_20 (by decide +kernel)
theorem sailPlan6_20 : Plan 20 6 :=
  assemble sail6_20 sail6_20blk0
end Aster71.Swell
end

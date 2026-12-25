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
theorem sail6_20 : Page 20 6 8376 4306 31000 106 173609810093146047 := by
  refine run_page (i:=244) (x:=768340) (xs:=[
    ⟨265,769784⟩,
    ⟨327,785379⟩,
    ⟨431,829468⟩,
    ⟨576,906664⟩,
    ⟨763,1019750⟩,
    ⟨991,1170564⟩,
    ⟨1260,1361251⟩,
    ⟨1571,1593888⟩,
    ⟨1923,1868126⟩,
    ⟨2317,2184431⟩,
    ⟨2752,2543034⟩,
    ⟨3229,2959347⟩,
    ⟨3747,3411480⟩,
    ⟨4306,3899424⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_20blk0 : Coverage 20 6 8376 4306 31000 106 173609810093146047 2621420 4639441 :=
  agree (xs:=[
    ⟨8733,141,3214142,248858533253501⟩,
    ⟨8828,129,3645603,270558834416287⟩,
    ⟨8903,119,4064876,291836095150189⟩,
    ⟨8956,110,4483502,313173881197638⟩,
    ⟨8975,107,4639440,321219270121461⟩]) sail6_20 (by decide +kernel)
theorem sailPlan6_20 : Plan 20 6 :=
  assemble sail6_20 sail6_20blk0
end Aster71.Swell
end

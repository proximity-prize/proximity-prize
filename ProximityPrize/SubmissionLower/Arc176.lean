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
theorem sail9_18 : Page 18 9 4822 1853 13258 27 15702784922079888 := by
  refine run_page (i:=195) (x:=589656) (xs:=[
    ⟨217,591533⟩,
    ⟨281,610352⟩,
    ⟨388,671262⟩,
    ⟨537,793026⟩,
    ⟨729,956662⟩,
    ⟨964,1160229⟩,
    ⟨1242,1402737⟩,
    ⟨1562,1682808⟩,
    ⟨1925,2001057⟩,
    ⟨2331,2357341⟩,
    ⟨2779,2750699⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail9_18blk0 : Coverage 18 9 4822 1853 13258 27 15702784922079888 2359278 4474939 :=
  agree (xs:=[
    ⟨4448,55,2883476,16365468375850⟩,
    ⟨4468,52,3116713,16962126460372⟩,
    ⟨4503,51,3297671,17447586926589⟩,
    ⟨4529,50,3454235,17866090419926⟩,
    ⟨4549,49,3595647,18243525183577⟩,
    ⟨4564,48,3724622,18587984611132⟩,
    ⟨4597,48,3844803,18914949806860⟩,
    ⟨4606,47,3959350,19219506282396⟩,
    ⟨4612,46,4067380,19508534260950⟩,
    ⟨4640,46,4173691,19795240083346⟩,
    ⟨4667,46,4276204,20073375658587⟩,
    ⟨4669,45,4377954,20343058630594⟩,
    ⟨4694,45,4474938,20606638858044⟩]) sail9_18 (by decide +kernel)
theorem sail9_18blk13 : Coverage 18 9 4822 1853 13258 27 15702784922079888 4474939 4818151 :=
  agree (xs:=[
    ⟨4692,44,4567503,20853388255861⟩,
    ⟨4715,44,4658710,21100262443826⟩,
    ⟨4737,44,4745953,21337489343388⟩,
    ⟨4728,43,4818150,21528840965338⟩]) sail9_18 (by decide +kernel)
theorem sailPlan9_18 : Plan 18 9 :=
  assemble sail9_18 (Coverage.join sail9_18blk0 sail9_18blk13)
end Aster71.Swell
end

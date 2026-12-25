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
theorem sail6_19 : Page 19 6 8376 4171 31000 106 151852768545279254 := by
  refine run_page (i:=234) (x:=737858) (xs:=[
    ⟨255,739337⟩,
    ⟨315,754621⟩,
    ⟨415,797195⟩,
    ⟨556,872446⟩,
    ⟨737,982137⟩,
    ⟨958,1128594⟩,
    ⟨1219,1313935⟩,
    ⟨1520,1539438⟩,
    ⟨1862,1806235⟩,
    ⟨2243,2112431⟩,
    ⟨2665,2458957⟩,
    ⟨3127,2859464⟩,
    ⟨3629,3297636⟩,
    ⟨4171,3770746⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_19blk0 : Coverage 19 6 8376 4171 31000 106 151852768545279254 2490349 4461001 :=
  agree (xs:=[
    ⟨8625,144,3012851,222495637326772⟩,
    ⟨8675,131,3381828,239337331224597⟩,
    ⟨8792,124,3740883,256428622532474⟩,
    ⟨8905,118,4101330,273634841565457⟩,
    ⟨8969,111,4461000,290732985519366⟩]) sail6_19 (by decide +kernel)
theorem sailPlan6_19 : Plan 19 6 :=
  assemble sail6_19 sail6_19blk0
end Aster71.Swell
end

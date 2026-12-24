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
theorem sail6_17 : Page 17 6 8376 3918 31000 118 131480235930868709 := by
  refine run_page (i:=264) (x:=872115) (xs:=[
    ⟨492,957942⟩,
    ⟨720,1096701⟩,
    ⟨949,1254689⟩,
    ⟨1177,1423942⟩,
    ⟨1405,1601943⟩,
    ⟨1634,1787413⟩,
    ⟨1862,1977215⟩,
    ⟨2091,2171880⟩,
    ⟨2319,2368865⟩,
    ⟨2547,2568375⟩,
    ⟨2776,2770813⟩,
    ⟨3004,2983605⟩,
    ⟨3232,3197860⟩,
    ⟨3461,3413066⟩,
    ⟨3689,3627339⟩,
    ⟨3918,3842559⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_17blk0 : Coverage 17 6 8376 3918 31000 118 131480235930868709 2228207 4104581 :=
  agree (xs:=[
    ⟨8272,146,2542039,174430698959187⟩,
    ⟨8366,139,2791334,184444292489520⟩,
    ⟨8393,130,3023142,193639963462323⟩,
    ⟨8513,127,3262414,203460184836290⟩,
    ⟨8626,124,3503177,213367255729325⟩,
    ⟨8731,121,3744079,223292275340377⟩,
    ⟨8828,118,3985130,233223390791612⟩,
    ⟨8973,118,4202581,242558301719799⟩]) sail6_17 (by decide +kernel)
theorem sailPlan6_17 : Plan 17 6 :=
  assemble sail6_17 sail6_17blk0
end Aster71.Swell
end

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
theorem sail6_16 : Page 16 6 8376 3805 31000 118 103033388550010518 := by
  refine run_page (i:=206) (x:=649467) (xs:=[
    ⟨225,650924⟩,
    ⟨280,665399⟩,
    ⟨372,705318⟩,
    ⟨500,774438⟩,
    ⟨666,875952⟩,
    ⟨868,1010919⟩,
    ⟨1106,1181168⟩,
    ⟨1382,1389266⟩,
    ⟨1694,1633966⟩,
    ⟨2043,1915659⟩,
    ⟨2428,2232887⟩,
    ⟨2851,2586612⟩,
    ⟨3310,2979996⟩,
    ⟨3805,3412096⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_16blk0 : Coverage 16 6 8376 3805 31000 118 103033388550010518 2097136 3925681 :=
  agree (xs:=[
    ⟨8141,145,2397657,158321437762639⟩,
    ⟨8256,141,2611042,166442689119487⟩,
    ⟨8269,132,2808376,173669007543545⟩,
    ⟨8366,129,3007422,181229579370444⟩,
    ⟨8458,126,3208846,188880772806356⟩,
    ⟨8526,122,3413389,196589017110153⟩,
    ⟨8607,119,3620355,204443315508879⟩,
    ⟨8723,118,3825117,212363393826261⟩,
    ⟨8791,118,3925680,216360107925653⟩]) sail6_16 (by decide +kernel)
theorem sailPlan6_16 : Plan 16 6 :=
  assemble sail6_16 sail6_16blk0
end Aster71.Swell
end

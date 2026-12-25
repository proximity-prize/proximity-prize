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
theorem sail10_15 : Page .std 15 10 7000 2668 31500 62 83059086358295408 := by
  refine run_page (i:=358) (x:=1146512) (xs:=[
    ⟨391,1149113⟩,
    ⟨493,1178086⟩,
    ⟨662,1257620⟩,
    ⟨898,1395845⟩,
    ⟨1202,1640573⟩,
    ⟨1574,1979666⟩,
    ⟨2013,2382689⟩,
    ⟨2520,2849698⟩,
    ⟨3094,3379324⟩,
    ⟨3736,3972243⟩,
    ⟨4446,4628317⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail10_15blk0 : Coverage 15 10 7000 2668 31500 62 83059086358295408 1966065 4326344 :=
  agree (xs:=[
    ⟨6258,77,2531327,71693837176686⟩,
    ⟨6298,72,2805720,74725388359999⟩,
    ⟨6366,71,3013864,77163347634287⟩,
    ⟨6402,69,3193092,79222512371653⟩,
    ⟨6446,68,3353837,81096845866934⟩,
    ⟨6482,67,3498318,82777839499493⟩,
    ⟨6513,66,3633797,84351713193385⟩,
    ⟨6540,65,3762566,85846414621998⟩,
    ⟨6563,64,3884318,87259404856401⟩,
    ⟨6583,63,4001510,88620827355301⟩,
    ⟨6623,63,4113029,89930268923561⟩,
    ⟨6638,62,4221551,91188379725641⟩,
    ⟨6675,62,4326343,92421333396283⟩]) sail10_15 (by decide +kernel)
theorem sail10_15blk13 : Coverage 15 10 7000 2668 31500 62 83059086358295408 4326344 4460776 :=
  agree (xs:=[
    ⟨6709,62,4422640,93560439728752⟩,
    ⟨6723,62,4460775,94031168258633⟩]) sail10_15 (by decide +kernel)
theorem sail10_15Plan : ModePlan .std 15 10 :=
  assemble sail10_15 (Coverage.join sail10_15blk0 sail10_15blk13)
end Aster71.Swell
end

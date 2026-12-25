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
theorem sail5_16 : Page 16 5 9464 4571 63000 140 91656342389849338 := by
  refine run_page (i:=172) (x:=555237) (xs:=[
    ⟨181,555607⟩,
    ⟨208,560422⟩,
    ⟨252,575222⟩,
    ⟨314,603294⟩,
    ⟨393,645224⟩,
    ⟨491,702785⟩,
    ⟨605,774975⟩,
    ⟨738,864497⟩,
    ⟨888,970751⟩,
    ⟨1056,1094895⟩,
    ⟨1242,1237164⟩,
    ⟨1445,1396779⟩,
    ⟨1666,1574366⟩,
    ⟨1904,1768893⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel
theorem sail5_16blk0 : Coverage 16 5 9464 4571 63000 140 91656342389849338 2097136 3747241 :=
  agree (xs:=[
    ⟨9632,189,2481171,280781049836378⟩,
    ⟨9720,176,2755599,300105002026868⟩,
    ⟨9893,171,3016558,319195466985236⟩,
    ⟨9943,160,3281311,337840417804725⟩,
    ⟨10061,154,3546007,357017369903299⟩,
    ⟨10045,145,3747240,371128306772849⟩]) sail5_16 (by decide +kernel)
theorem sailPlan5_16 : Plan 16 5 :=
  assemble sail5_16 sail5_16blk0
end Aster71.Swell
end

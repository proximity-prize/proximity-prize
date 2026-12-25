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
theorem sail8_8 : Page 8 8 5404 1960 16000 60 11999364111570986 := by
  refine run_page (i:=138) (x:=433447) (xs:=[
    ⟨159,435886⟩,
    ⟨220,457260⟩,
    ⟨323,510797⟩,
    ⟨466,599262⟩,
    ⟨650,726304⟩,
    ⟨875,894309⟩,
    ⟨1141,1104034⟩,
    ⟨1448,1355005⟩,
    ⟨1795,1656082⟩,
    ⟨2184,1997945⟩,
    ⟨2613,2374987⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_8blk0 : Coverage 8 8 5404 1960 16000 60 11999364111570986 1048568 2748110 :=
  agree (xs:=[
    ⟨4668,75,1607790,17042826246645⟩,
    ⟨4707,71,1796404,17691888945831⟩,
    ⟨4744,69,1943407,18217301022485⟩,
    ⟨4779,68,2062777,18651707767858⟩,
    ⟨4807,67,2167288,19029561870402⟩,
    ⟨4831,66,2264265,19378052953947⟩,
    ⟨4863,66,2349495,19691909823407⟩,
    ⟨4878,65,2426368,19968473562502⟩,
    ⟨4890,64,2497371,20224372413639⟩,
    ⟨4900,63,2565015,20467617068084⟩,
    ⟨4923,63,2629146,20701422333136⟩,
    ⟨4929,62,2688625,20915958144124⟩,
    ⟨4950,62,2748109,21131497480910⟩]) sail8_8 (by decide +kernel)
theorem sail8_8blk13 : Coverage 8 8 5404 1960 16000 60 11999364111570986 2748110 2855201 :=
  agree (xs:=[
    ⟨4970,62,2804760,21338358291874⟩,
    ⟨4988,62,2855200,21525867357865⟩]) sail8_8 (by decide +kernel)
theorem sailPlan8_8 : Plan 8 8 :=
  assemble sail8_8 (Coverage.join sail8_8blk0 sail8_8blk13)
end Aster71.Swell
end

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
theorem sail5_18 : Page 18 5 9464 4865 63000 126 120196944925561726 := by
  refine run_page (i:=187) (x:=601818) (xs:=[
    ⟨197,602278⟩,
    ⟨225,607287⟩,
    ⟨272,622966⟩,
    ⟨338,652673⟩,
    ⟨422,697048⟩,
    ⟨525,757268⟩,
    ⟨647,834188⟩,
    ⟨788,928713⟩,
    ⟨948,1041623⟩,
    ⟨1126,1172699⟩,
    ⟨1323,1322900⟩,
    ⟨1539,1492259⟩,
    ⟨1774,1680647⟩,
    ⟨2027,1887022⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel
theorem sail5_18blk0 : Coverage 18 5 9464 4865 63000 126 120196944925561726 2359278 4104121 :=
  agree (xs:=[
    ⟨10049,187,2905260,359093420585941⟩,
    ⟨10064,166,3292576,389745257891401⟩,
    ⟨10049,149,3653259,419108488967002⟩,
    ⟨10042,136,3995296,447645723837517⟩,
    ⟨10056,133,4104120,456782449075599⟩]) sail5_18 (by decide +kernel)
theorem sailPlan5_18 : Plan 18 5 :=
  assemble sail5_18 sail5_18blk0
end Aster71.Swell
end

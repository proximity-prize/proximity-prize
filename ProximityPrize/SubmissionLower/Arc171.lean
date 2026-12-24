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
theorem sail5_18 : Page 18 5 9464 4865 63000 140 139311970367387709 := by
  refine run_page (i:=227) (x:=769816) (xs:=[
    ⟨339,801426⟩,
    ⟨452,859630⟩,
    ⟨564,926972⟩,
    ⟨677,1000726⟩,
    ⟨789,1078068⟩,
    ⟨902,1159542⟩,
    ⟨1014,1243149⟩,
    ⟨1127,1329954⟩,
    ⟨1239,1418079⟩,
    ⟨1352,1508810⟩,
    ⟨1464,1600303⟩,
    ⟨1577,1693985⟩,
    ⟨1689,1788027⟩,
    ⟨1802,1883958⟩,
    ⟨1914,1979953⟩,
    ⟨2027,2077618⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel
theorem sail5_18blk0 : Coverage 18 5 9464 4865 63000 140 139311970367387709 2359278 4104581 :=
  agree (xs:=[
    ⟨10054,188,2895402,358308584593541⟩,
    ⟨10071,167,3281309,388796513330812⟩,
    ⟨10197,156,3657753,420269554605249⟩,
    ⟨10181,141,4029033,450613999759828⟩,
    ⟨10467,140,4419926,484557126018167⟩]) sail5_18 (by decide +kernel)
theorem sailPlan5_18 : Plan 18 5 :=
  assemble sail5_18 sail5_18blk0
end Aster71.Swell
end

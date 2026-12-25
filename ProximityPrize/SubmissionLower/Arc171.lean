import ProximityPrize.SubmissionLower.Arc119
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 46000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical

theorem sail5_18 : Page 18 5 9464 4865 63000 126 138618488978073812 := by
  refine run_page (i:=228) (x:=767557) (xs:=[
    ⟨231,767605⟩,
    ⟨240,768180⟩,
    ⟨254,770158⟩,
    ⟨275,775039⟩,
    ⟨300,783029⟩,
    ⟨332,795668⟩,
    ⟨370,813105⟩,
    ⟨413,835043⟩,
    ⟨462,862084⟩,
    ⟨516,893765⟩,
    ⟨577,931399⟩,
    ⟨643,973906⟩,
    ⟨715,1022051⟩,
    ⟨793,1075998⟩,
    ⟨876,1135179⟩,
    ⟨965,1200422⟩,
    ⟨1060,1271852⟩,
    ⟨1161,1349572⟩,
    ⟨1268,1433658⟩,
    ⟨1380,1523354⟩,
    ⟨1498,1619472⟩,
    ⟨1622,1722024⟩,
    ⟨1751,1830163⟩,
    ⟨1886,1944695⟩,
    ⟨2027,2065596⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel

theorem sail5_18blk0 : Coverage 18 5 9464 4865 63000 126 138618488978073812 2359278 4103684 :=
  agree (xs:=[
    ⟨10005,187,2862505,355219376309408⟩,
    ⟨10069,169,3237777,385419774607042⟩,
    ⟨10214,159,3604792,416257391117144⟩,
    ⟨10298,148,3974999,447079812797300⟩,
    ⟨10359,146,4103683,458014520556297⟩]) sail5_18 (by decide +kernel)

theorem sailPlan5_18 : Plan 18 5 :=
  assemble sail5_18 sail5_18blk0

end Aster71.Swell
end

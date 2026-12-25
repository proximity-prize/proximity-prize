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
theorem sail8_20 : Page 20 8 5404 2360 16000 60 28373624419770940 := by
  refine run_page (i:=201) (x:=614739) (xs:=[
    ⟨217,615723⟩,
    ⟨262,626145⟩,
    ⟨337,656202⟩,
    ⟨442,710150⟩,
    ⟨577,789774⟩,
    ⟨742,896731⟩,
    ⟨938,1033302⟩,
    ⟨1163,1199152⟩,
    ⟨1419,1396156⟩,
    ⟨1704,1641826⟩,
    ⟨2020,1917418⟩,
    ⟨2365,2218396⟩,
    ⟨2741,2546485⟩,
    ⟨3146,2899925⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_20blk0 : Coverage 20 8 5404 2360 16000 60 28373624419770940 2621420 4996321 :=
  agree (xs:=[
    ⟨5274,71,3222820,33762738832782⟩,
    ⟨5299,66,3533446,35513841037215⟩,
    ⟨5339,63,3812822,37147689237776⟩,
    ⟨5386,61,4072613,38687530246868⟩,
    ⟨5449,60,4324445,40196834989109⟩,
    ⟨5527,60,4552614,41599108134881⟩,
    ⟨5590,60,4736904,42752690575020⟩,
    ⟨5639,60,4880241,43659370556666⟩,
    ⟨5675,60,4985550,44329669601449⟩,
    ⟨5679,60,4996320,44404361023061⟩]) sail8_20 (by decide +kernel)
theorem sailPlan8_20 : Plan 20 8 :=
  assemble sail8_20 sail8_20blk0
end Aster71.Swell
end

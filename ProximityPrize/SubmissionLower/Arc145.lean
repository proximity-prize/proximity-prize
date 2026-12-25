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
theorem sail7_13 : Page 13 7 6485 2515 24000 67 27955575835093487 := by
  refine run_page (i:=179) (x:=561148) (xs:=[
    ⟨202,563462⟩,
    ⟨271,585791⟩,
    ⟨384,641807⟩,
    ⟨544,737268⟩,
    ⟨749,874365⟩,
    ⟨999,1055872⟩,
    ⟨1295,1283945⟩,
    ⟨1637,1558621⟩,
    ⟨2024,1896460⟩,
    ⟨2456,2276064⟩,
    ⟨2934,2696138⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_13blk0 : Coverage 13 7 6485 2515 24000 67 27955575835093487 1703923 3159500 :=
  agree (xs:=[
    ⟨5904,97,2047770,40811131981465⟩,
    ⟨5946,94,2192826,42091867271274⟩,
    ⟨5983,92,2311999,43154594447872⟩,
    ⟨6009,90,2414839,44071591213656⟩,
    ⟨6044,89,2511595,44941306501145⟩,
    ⟨6061,87,2604226,45762695177427⟩,
    ⟨6103,87,2689396,46538219532850⟩,
    ⟨6113,85,2773792,47284686607848⟩,
    ⟨6152,85,2854717,48020984596367⟩,
    ⟨6157,83,2934436,48726779126707⟩,
    ⟨6193,83,3010915,49420907906290⟩,
    ⟨6193,81,3085507,50084077261218⟩,
    ⟨6227,81,3159499,50752944803670⟩]) sail7_13 (by decide +kernel)
theorem sail7_13blk13 : Coverage 13 7 6485 2515 24000 67 27955575835093487 3159500 3569001 :=
  agree (xs:=[
    ⟨6241,80,3229933,51385862401302⟩,
    ⟨6273,80,3300432,52022031600854⟩,
    ⟨6285,79,3369047,52638411626944⟩,
    ⟨6297,78,3439399,53266268040974⟩,
    ⟨6328,78,3509424,53897432855244⟩,
    ⟨6314,76,3569000,54433671745629⟩]) sail7_13 (by decide +kernel)
theorem sailPlan7_13 : Plan 13 7 :=
  assemble sail7_13 (Coverage.join sail7_13blk0 sail7_13blk13)
end Aster71.Swell
end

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
theorem sail7_20 : Page .std 20 7 7000 3083 31500 77 73523319071211586 := by
  refine run_page (i:=259) (x:=851765) (xs:=[
    ⟨286,854115⟩,
    ⟨369,879515⟩,
    ⟨507,947396⟩,
    ⟨700,1063594⟩,
    ⟨948,1231674⟩,
    ⟨1251,1455327⟩,
    ⟨1610,1737900⟩,
    ⟨2024,2108595⟩,
    ⟨2492,2541105⟩,
    ⟨3016,3025539⟩,
    ⟨3596,3561851⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_20blk0 : Coverage 20 7 7000 3083 31500 77 73523319071211586 2621420 4817638 :=
  agree (xs:=[
    ⟨6903,100,3090075,89326467324326⟩,
    ⟨6940,94,3357723,93751886750929⟩,
    ⟨7009,91,3602581,97918053080768⟩,
    ⟨7086,89,3836349,101927993815135⟩,
    ⟨7110,85,4066781,105789638808438⟩,
    ⟨7147,82,4295027,109652936368439⟩,
    ⟨7201,80,4521200,113516546731421⟩,
    ⟨7250,78,4747532,117376254999563⟩,
    ⟨7254,77,4817637,118567868747270⟩]) sail7_20 (by decide +kernel)
theorem sail7_20Plan : ModePlan .std 20 7 :=
  assemble sail7_20 sail7_20blk0
end Aster71.Swell
end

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
theorem sail10_12 : Page .std 12 10 7000 2601 31500 62 71419295835740991 := by
  refine run_page (i:=330) (x:=1065555) (xs:=[
    ⟨363,1068363⟩,
    ⟨462,1097676⟩,
    ⟨627,1177101⟩,
    ⟨859,1315021⟩,
    ⟨1157,1529538⟩,
    ⟨1521,1862354⟩,
    ⟨1951,2257770⟩,
    ⟨2448,2716010⟩,
    ⟨3011,3235794⟩,
    ⟨3639,3816006⟩,
    ⟨4335,4459307⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail10_12blk0 : Coverage 12 10 7000 2601 31500 62 71419295835740991 1572852 3894999 :=
  agree (xs:=[
    ⟨6146,78,2240743,65127894565619⟩,
    ⟨6191,73,2503849,67822940948605⟩,
    ⟨6244,71,2706061,70003515441931⟩,
    ⟨6297,70,2878037,71877150111733⟩,
    ⟨6339,69,3026887,73498597404067⟩,
    ⟨6374,68,3161950,74966232762764⟩,
    ⟨6403,67,3285241,76303091760778⟩,
    ⟨6428,66,3401560,77563204963608⟩,
    ⟨6449,65,3510590,78744367565722⟩,
    ⟨6487,65,3613323,79873099105757⟩,
    ⟨6502,64,3710818,80925893085538⟩,
    ⟨6515,63,3805783,81954739480581⟩,
    ⟨6547,63,3894998,82932103809021⟩]) sail10_12 (by decide +kernel)
theorem sail10_12blk13 : Coverage 12 10 7000 2601 31500 62 71419295835740991 3894999 3925483 :=
  agree (xs:=[
    ⟨6536,62,3925482,83269239132118⟩]) sail10_12 (by decide +kernel)
theorem sail10_12Plan : ModePlan .std 12 10 :=
  assemble sail10_12 (Coverage.join sail10_12blk0 sail10_12blk13)
end Aster71.Swell
end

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
theorem sail9_17 : Page .std 17 9 7000 2699 31500 62 73657194711076234 := by
  refine run_page (i:=328) (x:=1057602) (xs:=[
    ⟨358,1059895⟩,
    ⟨450,1085745⟩,
    ⟨604,1157823⟩,
    ⟨819,1283277⟩,
    ⟨1096,1466557⟩,
    ⟨1434,1774552⟩,
    ⟨1834,2142026⟩,
    ⟨2295,2566837⟩,
    ⟨2818,3049529⟩,
    ⟨3402,3588973⟩,
    ⟨4048,4185975⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail9_17blk0 : Coverage 17 9 7000 2699 31500 62 73657194711076234 2228207 4263130 :=
  agree (xs:=[
    ⟨6388,82,2658613,70560301638775⟩,
    ⟨6412,77,2886975,73172333547181⟩,
    ⟨6476,76,3073389,75417408998021⟩,
    ⟨6506,74,3227982,77259867372530⟩,
    ⟨6547,73,3371103,78975001006897⟩,
    ⟨6581,72,3501036,80537454107348⟩,
    ⟨6610,71,3622188,81992156265022⟩,
    ⟨6635,70,3736699,83363713228870⟩,
    ⟨6658,69,3849385,84711285262157⟩,
    ⟨6700,69,3956443,86010946846602⟩,
    ⟨6719,68,4063603,87288799340526⟩,
    ⟨6734,67,4163418,88487180091224⟩,
    ⟨6772,67,4263129,89692377587504⟩]) sail9_17 (by decide +kernel)
theorem sail9_17blk13 : Coverage 17 9 7000 2699 31500 62 73657194711076234 4263130 4639207 :=
  agree (xs:=[
    ⟨6784,66,4359423,90846297214735⟩,
    ⟨6819,66,4452633,91975709283861⟩,
    ⟨6827,65,4542443,93048826813717⟩,
    ⟨6860,65,4631658,94131258780508⟩,
    ⟨6784,62,4639206,94190895773965⟩]) sail9_17 (by decide +kernel)
theorem sail9_17Plan : ModePlan .std 17 9 :=
  assemble sail9_17 (Coverage.join sail9_17blk0 sail9_17blk13)
end Aster71.Swell
end

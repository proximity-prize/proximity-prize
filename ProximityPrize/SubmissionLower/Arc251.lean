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
theorem sail7_16 : Page .std 16 7 7000 2818 31500 77 49575143290993953 := by
  refine run_page (i:=223) (x:=734888) (xs:=[
    ⟨248,737287⟩,
    ⟨324,761604⟩,
    ⟨450,825054⟩,
    ⟨628,933950⟩,
    ⟨856,1090622⟩,
    ⟨1134,1298375⟩,
    ⟨1463,1560100⟩,
    ⟨1843,1881343⟩,
    ⟨2274,2279763⟩,
    ⟨2755,2724515⟩,
    ⟨3287,3216494⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_16blk0 : Coverage 16 7 7000 2818 31500 77 49575143290993953 2097136 3697575 :=
  agree (xs:=[
    ⟨6509,101,2364942,63913503514442⟩,
    ⟨6549,98,2510136,65852090791722⟩,
    ⟨6591,96,2640126,67593295625691⟩,
    ⟨6625,94,2760564,69206429159227⟩,
    ⟨6686,94,2875136,70769311958421⟩,
    ⟨6725,93,2980256,72194619910954⟩,
    ⟨6745,91,3084863,73588449958769⟩,
    ⟨6762,89,3188172,74968226156636⟩,
    ⟨6796,88,3292691,76372926736048⟩,
    ⟨6827,87,3393502,77735574621800⟩,
    ⟨6858,86,3496631,79118776948169⟩,
    ⟨6886,85,3595934,80463464693430⟩,
    ⟨6914,84,3697574,81825076889359⟩]) sail7_16 (by decide +kernel)
theorem sail7_16blk13 : Coverage 16 7 7000 2818 31500 77 49575143290993953 3697575 4103914 :=
  agree (xs:=[
    ⟨6960,84,3794137,83147988415709⟩,
    ⟨6963,82,3893152,84462701542003⟩,
    ⟨6962,80,3988246,85737669391559⟩,
    ⟨7006,80,4085171,87050975609156⟩,
    ⟨6945,77,4103913,87290551516444⟩]) sail7_16 (by decide +kernel)
theorem sail7_16Plan : ModePlan .std 16 7 :=
  assemble sail7_16 (Coverage.join sail7_16blk0 sail7_16blk13)
end Aster71.Swell
end

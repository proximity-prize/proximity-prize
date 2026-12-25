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
theorem sail8_9 : Page 9 8 5404 1980 16000 60 12648931017780139 := by
  refine run_page (i:=140) (x:=439724) (xs:=[
    ⟨161,442116⟩,
    ⟨223,463751⟩,
    ⟨326,517168⟩,
    ⟨471,606722⟩,
    ⟨657,735015⟩,
    ⟨884,904373⟩,
    ⟨1153,1116327⟩,
    ⟨1463,1369636⟩,
    ⟨1814,1675017⟩,
    ⟨2207,2020393⟩,
    ⟨2640,2400949⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_9blk0 : Coverage 9 8 5404 1980 16000 60 12648931017780139 1179639 2881659 :=
  agree (xs:=[
    ⟨4700,74,1707745,17726030918077⟩,
    ⟨4748,71,1899842,18422224511342⟩,
    ⟨4783,69,2044702,18954961141204⟩,
    ⟨4819,68,2168126,19413226688865⟩,
    ⟨4834,66,2274212,19803613488789⟩,
    ⟨4857,65,2371575,20164225644462⟩,
    ⟨4890,65,2460800,20499035062422⟩,
    ⟨4906,64,2543313,20805930661639⟩,
    ⟨4934,64,2620184,21094264282368⟩,
    ⟨4944,63,2689748,21352452822467⟩,
    ⟨4968,63,2756666,21603913236627⟩,
    ⟨4975,62,2821003,21841272613506⟩,
    ⟨4980,61,2881658,22065281156398⟩]) sail8_9 (by decide +kernel)
theorem sail8_9blk13 : Coverage 9 8 5404 1980 16000 60 12648931017780139 2881659 3033651 :=
  agree (xs:=[
    ⟨5001,61,2942101,22291352916940⟩,
    ⟨5021,61,2999665,22507613148870⟩,
    ⟨5033,61,3033650,22637812260444⟩]) sail8_9 (by decide +kernel)
theorem sailPlan8_9 : Plan 9 8 :=
  assemble sail8_9 (Coverage.join sail8_9blk0 sail8_9blk13)
end Aster71.Swell
end

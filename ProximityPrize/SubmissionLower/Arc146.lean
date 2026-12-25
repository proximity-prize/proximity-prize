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
theorem sail8_13 : Page 13 8 5404 2074 16000 60 16148136431060985 := by
  refine run_page (i:=160) (x:=498252) (xs:=[
    ⟨182,500544⟩,
    ⟨247,522156⟩,
    ⟨354,576133⟩,
    ⟨505,667557⟩,
    ⟨699,799123⟩,
    ⟨936,973414⟩,
    ⟨1215,1190697⟩,
    ⟨1538,1454454⟩,
    ⟨1904,1776004⟩,
    ⟨2313,2135401⟩,
    ⟨2765,2532626⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_13blk0 : Coverage 13 8 5404 2074 16000 60 16148136431060985 1703923 3590637 :=
  agree (xs:=[
    ⟨4876,72,2193248,21381068477218⟩,
    ⟨4918,69,2396345,22215761168009⟩,
    ⟨4950,67,2552196,22866779123369⟩,
    ⟨4988,66,2692206,23456097185601⟩,
    ⟨5018,65,2814828,23974613271588⟩,
    ⟨5027,63,2929367,24449365137567⟩,
    ⟨5066,63,3038110,24912985438140⟩,
    ⟨5086,62,3143737,25356398853328⟩,
    ⟨5102,61,3241258,25767961634402⟩,
    ⟨5135,61,3336239,26171927340006⟩,
    ⟨5147,60,3426813,26552490633666⟩,
    ⟨5176,60,3511650,26914512112031⟩,
    ⟨5203,60,3590636,27253408025834⟩]) sail8_13 (by decide +kernel)
theorem sail8_13blk13 : Coverage 13 8 5404 2074 16000 60 16148136431060985 3590637 3747451 :=
  agree (xs:=[
    ⟨5227,60,3660846,27556119123746⟩,
    ⟨5248,60,3722280,27822409892483⟩,
    ⟨5257,60,3747450,27937589177980⟩]) sail8_13 (by decide +kernel)
theorem sailPlan8_13 : Plan 13 8 :=
  assemble sail8_13 (Coverage.join sail8_13blk0 sail8_13blk13)
end Aster71.Swell
end

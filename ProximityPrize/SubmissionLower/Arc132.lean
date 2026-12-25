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
theorem sail8_6 : Page 6 8 5404 1920 16000 60 10787828592184684 := by
  refine run_page (i:=134) (x:=420943) (xs:=[
    ⟨155,423476⟩,
    ⟨215,444768⟩,
    ⟨315,496951⟩,
    ⟨455,583724⟩,
    ⟨636,708918⟩,
    ⟨856,873445⟩,
    ⟨1117,1079474⟩,
    ⟨1418,1325768⟩,
    ⟨1759,1620080⟩,
    ⟨2139,1954038⟩,
    ⟨2560,2324053⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_6blk0 : Coverage 6 8 5404 1920 16000 60 10787828592184684 786426 2494002 :=
  agree (xs:=[
    ⟨4580,76,1378947,15621153984474⟩,
    ⟨4618,71,1572179,16242722093785⟩,
    ⟨4666,70,1715632,16737415327891⟩,
    ⟨4703,69,1835142,17146823785557⟩,
    ⟨4733,68,1940011,17504482003097⟩,
    ⟨4756,67,2029596,17811413164713⟩,
    ⟨4776,66,2113864,18098438612931⟩,
    ⟨4792,65,2189871,18357381703274⟩,
    ⟨4819,65,2262873,18608722393014⟩,
    ⟨4829,64,2325869,18824995879575⟩,
    ⟨4851,64,2386268,19033174039508⟩,
    ⟨4871,64,2441175,19223347997453⟩,
    ⟨4876,63,2494001,19402471227310⟩]) sail8_6 (by decide +kernel)
theorem sail8_6blk13 : Coverage 6 8 5404 1920 16000 60 10787828592184684 2494002 2498301 :=
  agree (xs:=[
    ⟨4835,60,2498300,19412096713732⟩]) sail8_6 (by decide +kernel)
theorem sailPlan8_6 : Plan 6 8 :=
  assemble sail8_6 (Coverage.join sail8_6blk0 sail8_6blk13)
end Aster71.Swell
end

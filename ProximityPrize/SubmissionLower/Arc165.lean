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
theorem sail6_19 : Page 19 6 8376 4171 31000 106 154290815753258963 := by
  refine run_page (i:=244) (x:=771887) (xs:=[
    ⟨257,772460⟩,
    ⟨293,778809⟩,
    ⟨354,799062⟩,
    ⟨438,836880⟩,
    ⟨548,895292⟩,
    ⟨681,973754⟩,
    ⟨838,1073807⟩,
    ⟨1020,1197240⟩,
    ⟨1226,1344344⟩,
    ⟨1457,1516460⟩,
    ⟨1711,1712338⟩,
    ⟨1990,1933474⟩,
    ⟨2293,2178875⟩,
    ⟨2620,2448215⟩,
    ⟨2972,2753891⟩,
    ⟨3347,3083440⟩,
    ⟨3747,3434979⟩,
    ⟨4171,3807624⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_19blk0 : Coverage 19 6 8376 4171 31000 106 154290815753258963 2490349 4461251 :=
  agree (xs:=[
    ⟨8630,144,3019590,222811810625644⟩,
    ⟨8682,131,3391938,239807931757845⟩,
    ⟨8800,124,3752997,257001907953009⟩,
    ⟨8914,118,4115564,274312289935199⟩,
    ⟨8968,111,4461250,290654119051761⟩]) sail6_19 (by decide +kernel)
theorem sailPlan6_19 : Plan 19 6 :=
  assemble sail6_19 sail6_19blk0
end Aster71.Swell
end

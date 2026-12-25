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
theorem sail5_14 : Page 14 5 9464 4277 63000 140 69331317483322491 := by
  refine run_page (i:=159) (x:=513380) (xs:=[
    ⟨168,513790⟩,
    ⟨193,518384⟩,
    ⟨234,532312⟩,
    ⟨292,558713⟩,
    ⟨367,598698⟩,
    ⟨458,652344⟩,
    ⟨565,720307⟩,
    ⟨689,804000⟩,
    ⟨830,904132⟩,
    ⟨988,1021174⟩,
    ⟨1161,1153780⟩,
    ⟨1352,1304228⟩,
    ⟨1559,1470826⟩,
    ⟨1782,1653333⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel
theorem sail5_14blk0 : Coverage 14 5 9464 4277 63000 140 69331317483322491 1834994 3390361 :=
  agree (xs:=[
    ⟨9263,196,2055758,216953751278100⟩,
    ⟨9350,189,2214948,226542223650974⟩,
    ⟨9423,182,2372666,236031655825740⟩,
    ⟨9500,176,2532328,245675342749756⟩,
    ⟨9568,170,2693802,255430364452650⟩,
    ⟨9644,165,2858063,265381184625313⟩,
    ⟨9714,160,3025876,275552403401010⟩,
    ⟨9776,155,3195296,285821375256312⟩,
    ⟨9851,151,3368676,296370080717260⟩,
    ⟨9870,151,3390360,297745549075202⟩]) sail5_14 (by decide +kernel)
theorem sailPlan5_14 : Plan 14 5 :=
  assemble sail5_14 sail5_14blk0
end Aster71.Swell
end

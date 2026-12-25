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
theorem sail7_14 : Page 14 7 6485 2570 24000 67 30232170590606340 := by
  refine run_page (i:=180) (x:=560745) (xs:=[
    ⟨195,561799⟩,
    ⟨238,572342⟩,
    ⟨310,602182⟩,
    ⟨411,655134⟩,
    ⟨540,732227⟩,
    ⟨698,835653⟩,
    ⟨885,966991⟩,
    ⟨1101,1127274⟩,
    ⟨1345,1316089⟩,
    ⟨1618,1534038⟩,
    ⟨1920,1793486⟩,
    ⟨2251,2082337⟩,
    ⟨2610,2395658⟩,
    ⟨2998,2734316⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_14blk0 : Coverage 14 7 6485 2570 24000 67 30232170590606340 1834994 3447978 :=
  agree (xs:=[
    ⟨5971,97,2170510,43790922457032⟩,
    ⟨6006,93,2331328,45277415213449⟩,
    ⟨6047,91,2462561,46522038453294⟩,
    ⟨6077,89,2577817,47614232260869⟩,
    ⟨6117,88,2687511,48660449576687⟩,
    ⟨6153,87,2791588,49652737212852⟩,
    ⟨6169,85,2890808,50589419831008⟩,
    ⟨6199,84,2988354,51515528028749⟩,
    ⟨6226,83,3081849,52407243430755⟩,
    ⟨6252,82,3175447,53296873282647⟩,
    ⟨6276,81,3266976,54167760187732⟩,
    ⟨6318,81,3358373,55044459752227⟩,
    ⟨6320,79,3447977,55888047617211⟩]) sail7_14 (by decide +kernel)
theorem sail7_14blk13 : Coverage 14 7 6485 2570 24000 67 30232170590606340 3447978 3747241 :=
  agree (xs:=[
    ⟨6360,79,3537197,56742531772447⟩,
    ⟨6358,77,3624534,57565891678676⟩,
    ⟨6396,77,3711466,58401284933925⟩,
    ⟨6412,77,3747240,58754419022797⟩]) sail7_14 (by decide +kernel)
theorem sailPlan7_14 : Plan 14 7 :=
  assemble sail7_14 (Coverage.join sail7_14blk0 sail7_14blk13)
end Aster71.Swell
end

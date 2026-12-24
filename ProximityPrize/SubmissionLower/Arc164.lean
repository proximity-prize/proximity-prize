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
theorem sail8_18 : Page 18 8 5404 2262 16000 60 27040681414571684 := by
  refine run_page (i:=232) (x:=741952) (xs:=[
    ⟨406,802699⟩,
    ⟨580,905003⟩,
    ⟨754,1022170⟩,
    ⟨928,1148725⟩,
    ⟨1102,1282150⟩,
    ⟨1276,1420836⟩,
    ⟨1450,1583667⟩,
    ⟨1624,1746777⟩,
    ⟨1798,1909989⟩,
    ⟨1972,2073270⟩,
    ⟨2146,2236603⟩,
    ⟨2320,2399975⟩,
    ⟨2494,2563376⟩,
    ⟨2668,2726800⟩,
    ⟨2842,2890243⟩,
    ⟨3016,3053700⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_18blk0 : Coverage 18 8 5404 2262 16000 60 27040681414571684 2359278 4639961 :=
  agree (xs:=[
    ⟨5116,71,2829004,28741543263873⟩,
    ⟨5143,67,3069063,29969400522042⟩,
    ⟨5184,65,3274362,31054469746029⟩,
    ⟨5215,63,3464609,32058131492342⟩,
    ⟨5260,62,3647826,33033470523368⟩,
    ⟨5302,61,3828319,33994175777400⟩,
    ⟨5361,61,3998143,34917277425895⟩,
    ⟨5395,60,4163933,35800254268084⟩,
    ⟨5444,60,4307286,36588443695132⟩,
    ⟨5486,60,4430160,37269182705839⟩,
    ⟨5519,60,4526704,37811599699823⟩,
    ⟨5544,60,4599844,38224703257815⟩,
    ⟨5562,60,4652504,38523132616576⟩]) sail8_18 (by decide +kernel)
theorem sailPlan8_18 : Plan 18 8 :=
  assemble sail8_18 sail8_18blk0
end Aster71.Swell
end

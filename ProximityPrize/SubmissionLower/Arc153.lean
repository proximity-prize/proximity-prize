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
theorem sail8_15 : Page 15 8 5404 2140 16000 60 18450829293762515 := by
  refine run_page (i:=168) (x:=516922) (xs:=[
    ⟨182,517926⟩,
    ⟨223,528070⟩,
    ⟨292,556911⟩,
    ⟨388,607627⟩,
    ⟨511,681704⟩,
    ⟨662,781357⟩,
    ⟨840,907372⟩,
    ⟨1045,1060572⟩,
    ⟨1278,1241963⟩,
    ⟨1538,1452807⟩,
    ⟨1826,1704070⟩,
    ⟨2141,1978945⟩,
    ⟨2484,2278292⟩,
    ⟨2853,2600358⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_15blk0 : Coverage 15 8 5404 2140 16000 60 18450829293762515 1966065 4027028 :=
  agree (xs:=[
    ⟨4987,72,2467508,24016846343901⟩,
    ⟨5010,68,2672778,24913192910258⟩,
    ⟨5045,66,2847191,25703663517538⟩,
    ⟨5085,65,2999193,26404072936748⟩,
    ⟨5102,63,3141797,27048713350195⟩,
    ⟨5150,63,3275627,27671754543033⟩,
    ⟨5178,62,3407679,28274760171276⟩,
    ⟨5202,61,3532479,28847550516008⟩,
    ⟨5223,60,3652596,29397673528628⟩,
    ⟨5261,60,3763755,29915816656595⟩,
    ⟨5296,60,3866139,30396300076145⟩,
    ⟨5326,60,3953896,30812369815004⟩,
    ⟨5351,60,4027027,31162065276858⟩]) sail8_15 (by decide +kernel)
theorem sail8_15blk13 : Coverage 15 8 5404 2140 16000 60 18450829293762515 4027028 4104121 :=
  agree (xs:=[
    ⟨5371,60,4085532,31442929227488⟩,
    ⟨5378,60,4104120,31541461827354⟩]) sail8_15 (by decide +kernel)
theorem sailPlan8_15 : Plan 15 8 :=
  assemble sail8_15 (Coverage.join sail8_15blk0 sail8_15blk13)
end Aster71.Swell
end

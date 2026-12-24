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
theorem sail7_16 : Page 16 7 6485 2695 24000 67 42413783238373289 := by
  refine run_page (i:=242) (x:=786179) (xs:=[
    ⟨423,849590⟩,
    ⟨604,955742⟩,
    ⟨786,1077766⟩,
    ⟨967,1208760⟩,
    ⟨1148,1346842⟩,
    ⟨1330,1491203⟩,
    ⟨1511,1646187⟩,
    ⟨1693,1816870⟩,
    ⟨1874,1986705⟩,
    ⟨2055,2156603⟩,
    ⟨2237,2327486⟩,
    ⟨2418,2497464⟩,
    ⟨2599,2667468⟩,
    ⟨2781,2838432⟩,
    ⟨2962,3008473⟩,
    ⟨3144,3179466⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_16blk0 : Coverage 16 7 6485 2695 24000 67 42413783238373289 2097136 4104581 :=
  agree (xs:=[
    ⟨6113,97,2432968,51017755769152⟩,
    ⟨6162,94,2603343,52826928650197⟩,
    ⟨6197,91,2757673,54468031781941⟩,
    ⟨6203,87,2897343,55942315090002⟩,
    ⟨6234,85,3030154,57373555634088⟩,
    ⟨6302,85,3171262,58902775229368⟩,
    ⟨6331,83,3309508,60388313261382⟩,
    ⟨6375,82,3444557,61854058316487⟩,
    ⟨6396,80,3577046,63275984015407⟩,
    ⟨6437,79,3713812,64750285186211⟩,
    ⟨6453,77,3846860,66181540806628⟩,
    ⟨6512,77,3981849,67654577013023⟩,
    ⟨6524,75,4116060,69093653689105⟩]) sail7_16 (by decide +kernel)
theorem sailPlan7_16 : Plan 16 7 :=
  assemble sail7_16 sail7_16blk0
end Aster71.Swell
end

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
theorem sail8_9 : Page 9 8 5404 1980 16000 60 14065370473403036 := by
  refine run_page (i:=165) (x:=540317) (xs:=[
    ⟨319,600193⟩,
    ⟨474,696571⟩,
    ⟨629,805679⟩,
    ⟨783,922193⟩,
    ⟨938,1045348⟩,
    ⟨1093,1172896⟩,
    ⟨1247,1302914⟩,
    ⟨1402,1437540⟩,
    ⟨1557,1583123⟩,
    ⟨1711,1727791⟩,
    ⟨1866,1873416⟩,
    ⟨2021,2019054⟩,
    ⟨2175,2163763⟩,
    ⟨2330,2309419⟩,
    ⟨2485,2455082⟩,
    ⟨2640,2600749⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_9blk0 : Coverage 9 8 5404 1980 16000 60 14065370473403036 1179639 2749975 :=
  agree (xs:=[
    ⟨4684,74,1670290,17578450191607⟩,
    ⟨4728,71,1850919,18232865371872⟩,
    ⟨4759,69,1984189,18723615688334⟩,
    ⟨4793,68,2101569,19158517437326⟩,
    ⟨4818,67,2198781,19521479494030⟩,
    ⟨4838,66,2285578,19843529502070⟩,
    ⟨4855,65,2366893,20144111173105⟩,
    ⟨4884,65,2445307,20437910495080⟩,
    ⟨4895,64,2513857,20693156769220⟩,
    ⟨4919,64,2579750,20939573304175⟩,
    ⟨4942,64,2642898,21176978817313⟩,
    ⟨4948,63,2701664,21394270189177⟩,
    ⟨4981,64,2749974,21582907350628⟩]) sail8_9 (by decide +kernel)
theorem sail8_9blk13 : Coverage 9 8 5404 1980 16000 60 14065370473403036 2749975 3033821 :=
  agree (xs:=[
    ⟨4984,63,2802048,21772291179907⟩,
    ⟨4970,61,2853668,21958266731108⟩,
    ⟨4988,61,2905479,22151282154898⟩,
    ⟨5005,61,2954411,22334530806654⟩,
    ⟨5021,61,3000465,22507613148870⟩,
    ⟨5036,61,3043641,22670413656874⟩]) sail8_9 (by decide +kernel)
theorem sailPlan8_9 : Plan 9 8 :=
  assemble sail8_9 (Coverage.join sail8_9blk0 sail8_9blk13)
end Aster71.Swell
end

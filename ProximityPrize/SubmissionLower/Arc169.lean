import ProximityPrize.SubmissionLower.Arc119
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 46000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical

theorem sail8_20 : Page 20 8 5404 2360 16000 60 32200202804897331 := by
  refine run_page (i:=247) (x:=782767) (xs:=[
    ⟨252,782858⟩,
    ⟨266,784031⟩,
    ⟨289,788292⟩,
    ⟨322,797998⟩,
    ⟨363,813976⟩,
    ⟨414,837781⟩,
    ⟨475,870028⟩,
    ⟨544,909918⟩,
    ⟨623,958831⟩,
    ⟨711,1016453⟩,
    ⟨809,1083739⟩,
    ⟨915,1159559⟩,
    ⟨1031,1245555⟩,
    ⟨1157,1341963⟩,
    ⟨1291,1451929⟩,
    ⟨1435,1585811⟩,
    ⟨1588,1728204⟩,
    ⟨1750,1879085⟩,
    ⟨1922,2039371⟩,
    ⟨2103,2208117⟩,
    ⟨2293,2385313⟩,
    ⟨2492,2570950⟩,
    ⟨2701,2765957⟩,
    ⟨2919,2969395⟩,
    ⟨3146,3181260⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem sail8_20blk0 : Coverage 20 8 5404 2360 16000 60 32200202804897331 2621420 4995789 :=
  agree (xs:=[
    ⟨5221,71,3090110,32939546458536⟩,
    ⟨5251,67,3353381,34445466232443⟩,
    ⟨5280,64,3589941,35824849351967⟩,
    ⟨5343,63,3822407,37215200049528⟩,
    ⟨5377,61,4045082,38530653387773⟩,
    ⟨5429,60,4264267,39840183432289⟩,
    ⟨5498,60,4466088,41075667143050⟩,
    ⟨5558,60,4641584,42164188129652⟩,
    ⟨5605,60,4779056,43029541025958⟩,
    ⟨5641,60,4884354,43696517793006⟩,
    ⟨5668,60,4963327,44199061825625⟩,
    ⟨5680,60,4995788,44423040498059⟩]) sail8_20 (by decide +kernel)

theorem sailPlan8_20 : Plan 20 8 :=
  assemble sail8_20 sail8_20blk0

end Aster71.Swell
end

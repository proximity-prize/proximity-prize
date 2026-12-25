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
theorem sail8_7 : Page 7 8 5404 1940 16000 60 11379381049791502 := by
  refine run_page (i:=136) (x:=427187) (xs:=[
    ⟨157,429672⟩,
    ⟨217,450783⟩,
    ⟨319,503867⟩,
    ⟨460,591159⟩,
    ⟨643,717605⟩,
    ⟨865,883487⟩,
    ⟨1129,1091749⟩,
    ⟨1432,1339554⟩,
    ⟨1777,1638062⟩,
    ⟨2161,1975533⟩,
    ⟨2586,2349062⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_7blk0 : Coverage 7 8 5404 1940 16000 60 11379381049791502 917497 2615946 :=
  agree (xs:=[
    ⟨4613,75,1476924,16248782461291⟩,
    ⟨4667,72,1671570,16918160187840⟩,
    ⟨4707,70,1820527,17435344855625⟩,
    ⟨4732,68,1939325,17849265547891⟩,
    ⟨4761,67,2044645,18219286243181⟩,
    ⟨4797,67,2139118,18555459538893⟩,
    ⟨4816,66,2222358,18848690312230⟩,
    ⟨4832,65,2300008,19120827431558⟩,
    ⟨4845,64,2371812,19371457930245⟩,
    ⟨4870,64,2440447,19615194316318⟩,
    ⟨4878,63,2501625,19830855440693⟩,
    ⟨4899,63,2560179,20037728376016⟩,
    ⟨4919,63,2615945,20235662874386⟩]) sail8_7 (by decide +kernel)
theorem sail8_7blk13 : Coverage 7 8 5404 1940 16000 60 11379381049791502 2615946 2676751 :=
  agree (xs:=[
    ⟨4892,60,2667942,20414028451558⟩,
    ⟨4926,62,2676750,20454114841282⟩]) sail8_7 (by decide +kernel)
theorem sailPlan8_7 : Plan 7 8 :=
  assemble sail8_7 (Coverage.join sail8_7blk0 sail8_7blk13)
end Aster71.Swell
end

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
theorem sail7_15 : Page 15 7 6485 2630 24000 67 38151849683153413 := by
  refine run_page (i:=231) (x:=753859) (xs:=[
    ⟨408,816245⟩,
    ⟨585,920587⟩,
    ⟨762,1039731⟩,
    ⟨940,1169029⟩,
    ⟨1117,1304543⟩,
    ⟨1294,1445387⟩,
    ⟨1472,1591726⟩,
    ⟨1649,1757757⟩,
    ⟨1826,1923867⟩,
    ⟨2004,2090973⟩,
    ⟨2181,2257180⟩,
    ⟨2358,2423418⟩,
    ⟨2536,2590618⟩,
    ⟨2713,2756896⟩,
    ⟨2890,2923188⟩,
    ⟨3068,3090432⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_15blk0 : Coverage 15 7 6485 2630 24000 67 38151849683153413 1966065 3662627 :=
  agree (xs:=[
    ⟨6029,97,2278665,46949338055036⟩,
    ⟨6042,92,2428668,48409847960676⟩,
    ⟨6110,92,2559155,49753252704899⟩,
    ⟨6146,90,2687041,51035162742243⟩,
    ⟨6175,88,2806639,52238591793382⟩,
    ⟨6180,85,2916574,53337097637172⟩,
    ⟨6214,84,3022828,54415677086822⟩,
    ⟨6248,83,3131612,55513547900025⟩,
    ⟨6299,83,3239962,56620427996929⟩,
    ⟨6311,81,3346258,57687181374137⟩,
    ⟨6360,81,3452899,58777394062946⟩,
    ⟨6346,78,3554195,59788175504696⟩,
    ⟨6394,78,3662626,60883924977927⟩]) sail7_15 (by decide +kernel)
theorem sail7_15blk13 : Coverage 15 7 6485 2630 24000 67 38151849683153413 3662627 3926121 :=
  agree (xs:=[
    ⟨6460,79,3763481,61936773267918⟩,
    ⟨6441,76,3867921,62965418967254⟩,
    ⟨6419,73,3973594,64007803659416⟩]) sail7_15 (by decide +kernel)
theorem sailPlan7_15 : Plan 15 7 :=
  assemble sail7_15 (Coverage.join sail7_15blk0 sail7_15blk13)
end Aster71.Swell
end

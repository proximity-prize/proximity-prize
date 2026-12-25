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
theorem sail9_11 : Page .std 11 9 7000 2605 31500 62 55530253837507200 := by
  refine run_page (i:=267) (x:=874250) (xs:=[
    ⟨297,877019⟩,
    ⟨387,905514⟩,
    ⟨537,980736⟩,
    ⟨748,1109657⟩,
    ⟨1019,1295862⟩,
    ⟨1349,1557515⟩,
    ⟨1741,1918862⟩,
    ⟨2192,2335262⟩,
    ⟨2703,2807429⟩,
    ⟨3275,3336181⟩,
    ⟨3907,3920533⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail9_11blk0 : Coverage 11 9 7000 2605 31500 62 55530253837507200 1441781 3439129 :=
  agree (xs:=[
    ⟨6130,87,1972006,58370061322150⟩,
    ⟨6187,82,2217034,60910434846200⟩,
    ⟨6243,80,2396305,62856383763046⟩,
    ⟨6281,78,2543997,64455400705200⟩,
    ⟨6325,77,2677873,65914383984000⟩,
    ⟨6344,75,2794197,67175901636694⟩,
    ⟨6390,75,2902195,68365894977164⟩,
    ⟨6417,74,3005758,69490068419025⟩,
    ⟨6440,73,3102474,70546169007290⟩,
    ⟨6459,72,3192064,71523978504340⟩,
    ⟨6475,71,3276707,72445536580216⟩,
    ⟨6508,71,3358488,73343008539792⟩,
    ⟨6521,70,3439128,74217938028652⟩]) sail9_11 (by decide +kernel)
theorem sail9_11blk13 : Coverage 11 9 7000 2605 31500 62 55530253837507200 3439129 3568621 :=
  agree (xs:=[
    ⟨6552,70,3517035,75074622917412⟩,
    ⟨6411,62,3568620,75602071873555⟩]) sail9_11 (by decide +kernel)
theorem sail9_11Plan : ModePlan .std 11 9 :=
  assemble sail9_11 (Coverage.join sail9_11blk0 sail9_11blk13)
end Aster71.Swell
end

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
theorem sail10_11 : Page .std 11 10 7000 2581 31500 62 68435946233522381 := by
  refine run_page (i:=325) (x:=1052323) (xs:=[
    ⟨357,1054974⟩,
    ⟨456,1084262⟩,
    ⟨620,1163394⟩,
    ⟨850,1300325⟩,
    ⟨1146,1508776⟩,
    ⟨1507,1838988⟩,
    ⟨1935,2232659⟩,
    ⟨2428,2687275⟩,
    ⟨2986,3202488⟩,
    ⟨3610,3779037⟩,
    ⟨4301,4417741⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail10_11blk0 : Coverage 11 10 7000 2581 31500 62 68435946233522381 1441781 3747052 :=
  agree (xs:=[
    ⟨6082,79,2067758,62351946259326⟩,
    ⟨6143,74,2353890,65241379862605⟩,
    ⟨6203,72,2566333,67484895875608⟩,
    ⟨6241,70,2735457,69272125460446⟩,
    ⟨6284,69,2884819,70863039879320⟩,
    ⟨6320,68,3020409,72304662932164⟩,
    ⟨6351,67,3146866,73647576299870⟩,
    ⟨6395,67,3262322,74893105257246⟩,
    ⟨6417,66,3370309,76034595511418⟩,
    ⟨6435,65,3470755,77101842921053⟩,
    ⟨6471,65,3568081,78146688589906⟩,
    ⟨6484,64,3659389,79114876162552⟩,
    ⟨6516,64,3747051,80058743269900⟩]) sail10_11 (by decide +kernel)
theorem sail10_11Plan : ModePlan .std 11 10 :=
  assemble sail10_11 sail10_11blk0
end Aster71.Swell
end

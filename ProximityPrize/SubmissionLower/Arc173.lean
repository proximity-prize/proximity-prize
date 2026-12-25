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
theorem sail8_21 : Page 21 8 5404 2415 16000 60 31274878427613116 := by
  refine run_page (i:=209) (x:=636087) (xs:=[
    ⟨225,637117⟩,
    ⟨271,647729⟩,
    ⟨348,678461⟩,
    ⟨455,733257⟩,
    ⟨594,815039⟩,
    ⟨763,924378⟩,
    ⟨962,1062758⟩,
    ⟨1193,1232704⟩,
    ⟨1454,1434629⟩,
    ⟨1746,1689131⟩,
    ⟨2068,1969935⟩,
    ⟨2422,2278748⟩,
    ⟨2806,2613805⟩,
    ⟨3220,2975089⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_21blk0 : Coverage 21 8 5404 2415 16000 60 31274878427613116 2752491 5174761 :=
  agree (xs:=[
    ⟨5338,71,3383254,36472663950599⟩,
    ⟨5350,65,3727573,38505926600262⟩,
    ⟨5418,63,4035132,40450791099633⟩,
    ⟨5451,60,4332444,42295059447337⟩,
    ⟨5545,60,4607417,44086464644304⟩,
    ⟨5625,60,4841437,45635913513534⟩,
    ⟨5687,60,5022802,46854872377225⟩,
    ⟨5732,60,5154438,47750762671194⟩,
    ⟨5739,60,5174760,47890625255351⟩]) sail8_21 (by decide +kernel)
theorem sailPlan8_21 : Plan 21 8 :=
  assemble sail8_21 sail8_21blk0
end Aster71.Swell
end

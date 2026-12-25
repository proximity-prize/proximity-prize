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

theorem sail9_3 : Page 3 9 10400 4000 31200 52 240711876634906233 := by
  refine run_page (i:=116) (x:=882614) (xs:=[
    ⟨131,883539⟩,
    ⟨175,893189⟩,
    ⟨249,920804⟩,
    ⟨352,969519⟩,
    ⟨484,1040773⟩,
    ⟨646,1136916⟩,
    ⟨837,1270813⟩,
    ⟨1058,1474181⟩,
    ⟨1308,1705239⟩,
    ⟨1587,1963717⟩,
    ⟨1896,2250383⟩,
    ⟨2235,2565142⟩,
    ⟨2602,2906074⟩,
    ⟨3000,3275925⟩,
    ⟨3426,3671883⟩,
    ⟨3882,4095788⟩,
    ⟨4368,4547629⟩,
    ⟨4883,5026465⟩,
    ⟨5427,5532293⟩,
    ⟨6000,6065106⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem sail9_3blk0 : Coverage 3 9 10400 4000 31200 52 240711876634906233 393213 2140825 :=
  agree (xs:=[
    ⟨8563,150,1045109,249606026223651⟩,
    ⟨8680,141,1261341,261543053028520⟩,
    ⟨8786,137,1436307,271616519639477⟩,
    ⟨8876,134,1588211,280404324942378⟩,
    ⟨8950,131,1725396,288334121710074⟩,
    ⟨9021,129,1850104,295597148434492⟩,
    ⟨9097,128,1969918,302573670548907⟩,
    ⟨9155,126,2083160,309139064606857⟩,
    ⟨9184,125,2140824,312497948331910⟩]) sail9_3 (by decide +kernel)

theorem sailPlan9_3 : Plan 3 9 :=
  assemble sail9_3 sail9_3blk0

end Aster71.Swell
end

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
theorem sail7_20 : Page 20 7 6485 3002 24000 67 66976603824394034 := by
  refine run_page (i:=285) (x:=920471) (xs:=[
    ⟨486,988684⟩,
    ⟨687,1104658⟩,
    ⟨888,1237720⟩,
    ⟨1089,1381543⟩,
    ⟨1290,1533303⟩,
    ⟨1491,1710147⟩,
    ⟨1692,1898272⟩,
    ⟨1893,2086603⟩,
    ⟨2094,2275072⟩,
    ⟨2295,2463637⟩,
    ⟨2496,2652273⟩,
    ⟨2697,2840960⟩,
    ⟨2898,3029688⟩,
    ⟨3099,3218447⟩,
    ⟨3300,3407231⟩,
    ⟨3502,3596975⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_20blk0 : Coverage 20 7 6485 3002 24000 67 66976603824394034 2621420 4818421 :=
  agree (xs:=[
    ⟨6451,95,3118432,73558830821219⟩,
    ⟨6483,88,3431594,77877634700701⟩,
    ⟨6591,86,3733107,82232315897610⟩,
    ⟨6644,82,4029256,86417511270446⟩,
    ⟨6682,78,4321510,90544604547197⟩,
    ⟨6672,73,4592590,94385196124876⟩,
    ⟨6674,69,4862831,98198633224975⟩]) sail7_20 (by decide +kernel)
theorem sailPlan7_20 : Plan 20 7 :=
  assemble sail7_20 sail7_20blk0
end Aster71.Swell
end

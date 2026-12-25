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
theorem sail8_9 : Page .std 9 8 7000 2586 31500 77 40032722648262184 := by
  refine run_page (i:=210) (x:=694603) (xs:=[
    ⟨236,697302⟩,
    ⟨317,724883⟩,
    ⟨450,794485⟩,
    ⟨638,912688⟩,
    ⟨879,1082299⟩,
    ⟨1173,1306800⟩,
    ⟨1521,1588781⟩,
    ⟨1922,1936018⟩,
    ⟨2377,2356706⟩,
    ⟨2886,2827405⟩,
    ⟨3448,3347167⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_9blk0 : Coverage 9 8 7000 2586 31500 77 40032722648262184 1179639 2798506 :=
  agree (xs:=[
    ⟨6054,96,1642859,49970879636245⟩,
    ⟨6127,93,1835371,52010633978975⟩,
    ⟨6180,91,1979091,53541200752736⟩,
    ⟨6218,89,2099461,54820347988131⟩,
    ⟨6244,87,2200971,55899729561508⟩,
    ⟨6291,87,2296269,56927156031957⟩,
    ⟨6306,85,2381894,57834575819959⟩,
    ⟨6345,85,2462810,58706922952328⟩,
    ⟨6352,83,2537446,59498474456051⟩,
    ⟨6386,83,2609668,60275992466214⟩,
    ⟨6417,83,2675517,60988936200777⟩,
    ⟨6431,82,2738420,61659328614804⟩,
    ⟨6443,81,2798505,62300024197366⟩]) sail8_9 (by decide +kernel)
theorem sail8_9blk13 : Coverage 9 8 7000 2586 31500 77 40032722648262184 2798506 3033328 :=
  agree (xs:=[
    ⟨6470,81,2857256,62934084193451⟩,
    ⟨6480,80,2915144,63547362594594⟩,
    ⟨6505,80,2970215,64139529633711⟩,
    ⟨6529,80,3023084,64712654276197⟩,
    ⟨6482,77,3033327,64808631551879⟩]) sail8_9 (by decide +kernel)
theorem sail8_9Plan : ModePlan .std 9 8 :=
  assemble sail8_9 (Coverage.join sail8_9blk0 sail8_9blk13)
end Aster71.Swell
end

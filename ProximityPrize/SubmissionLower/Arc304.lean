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
theorem sail10_14 : Page .std 14 10 7000 2645 31500 62 78509742578027293 := by
  refine run_page (i:=344) (x:=1106138) (xs:=[
    ⟨377,1108807⟩,
    ⟨478,1138074⟩,
    ⟨646,1218108⟩,
    ⟨881,1356910⟩,
    ⟨1183,1587484⟩,
    ⟨1553,1925301⟩,
    ⟨1989,2325922⟩,
    ⟨2493,2790404⟩,
    ⟨3064,3317426⟩,
    ⟨3702,3906770⟩,
    ⟨4408,4559234⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail10_14blk0 : Coverage 14 10 7000 2645 31500 62 78509742578027293 1834994 4205310 :=
  agree (xs:=[
    ⟨6235,77,2477032,69899320394905⟩,
    ⟨6272,72,2740374,72722504892680⟩,
    ⟨6320,70,2939531,74976294547900⟩,
    ⟨6371,69,3112200,76943752548296⟩,
    ⟨6413,68,3266601,78699738534814⟩,
    ⟨6449,67,3409799,80325550598171⟩,
    ⟨6480,66,3543956,81846678895716⟩,
    ⟨6506,65,3668661,83263732321768⟩,
    ⟨6549,65,3784912,84600926768242⟩,
    ⟨6568,64,3896027,85857379519777⟩,
    ⟨6584,63,4002250,87062518961148⟩,
    ⟨6621,63,4105405,88245486827732⟩,
    ⟨6633,62,4205309,89376379483089⟩]) sail10_14 (by decide +kernel)
theorem sail10_14blk13 : Coverage 14 10 7000 2645 31500 62 78509742578027293 4205310 4282345 :=
  agree (xs:=[
    ⟨6661,62,4282344,90286182030283⟩]) sail10_14 (by decide +kernel)
theorem sail10_14Plan : ModePlan .std 14 10 :=
  assemble sail10_14 (Coverage.join sail10_14blk0 sail10_14blk13)
end Aster71.Swell
end

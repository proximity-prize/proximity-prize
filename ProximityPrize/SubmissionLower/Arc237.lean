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
theorem sail6_20 : Page .std 20 6 7000 3438 31500 77 79468079869648890 := by
  refine run_page (i:=215) (x:=714507) (xs:=[
    ⟨241,717129⟩,
    ⟨321,743905⟩,
    ⟨454,812810⟩,
    ⟨641,929487⟩,
    ⟨880,1096432⟩,
    ⟨1173,1318615⟩,
    ⟨1520,1598154⟩,
    ⟨1919,1943195⟩,
    ⟨2372,2362029⟩,
    ⟨2878,2829952⟩,
    ⟨3438,3347864⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_20blk0 : Coverage 20 6 7000 3438 31500 77 79468079869648890 2621420 4639207 :=
  agree (xs:=[
    ⟨7198,115,3138141,107982020913393⟩,
    ⟨7254,106,3499464,115894298061954⟩,
    ⟨7354,101,3848261,123754882527021⟩,
    ⟨7434,96,4196225,131563576556607⟩,
    ⟨7498,91,4550981,139499832362322⟩,
    ⟨7176,77,4639206,141238727534010⟩]) sail6_20 (by decide +kernel)
theorem sail6_20Plan : ModePlan .std 20 6 :=
  assemble sail6_20 sail6_20blk0
end Aster71.Swell
end

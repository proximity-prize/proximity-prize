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
theorem sail9_20 : Page .std 20 9 7000 2798 31500 62 89539487873082744 := by
  refine run_page (i:=363) (x:=1161072) (xs:=[
    ⟨394,1163387⟩,
    ⟨489,1189084⟩,
    ⟨648,1261607⟩,
    ⟨869,1388282⟩,
    ⟨1155,1611604⟩,
    ⟨1503,1927996⟩,
    ⟨1915,2305698⟩,
    ⟨2390,2742878⟩,
    ⟨2929,3239967⟩,
    ⟨3531,3795773⟩,
    ⟨4197,4411063⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail9_20blk0 : Coverage 20 9 7000 2798 31500 62 89539487873082744 2621420 5069301 :=
  agree (xs:=[
    ⟨6550,79,3126325,81917569922008⟩,
    ⟨6600,76,3365839,85027720224084⟩,
    ⟨6623,73,3559670,87541789804535⟩,
    ⟨6678,72,3743516,89973538520903⟩,
    ⟨6725,71,3912643,92216847375295⟩,
    ⟨6742,69,4069119,94268463795274⟩,
    ⟨6778,68,4221873,96284921262904⟩,
    ⟨6835,68,4369272,98257938345984⟩,
    ⟨6865,67,4512942,100153314629396⟩,
    ⟨6893,66,4655575,102033731942299⟩,
    ⟨6919,65,4797122,103902015090446⟩,
    ⟨6942,64,4934790,105721404323924⟩,
    ⟨6991,64,5069300,107523777991563⟩]) sail9_20 (by decide +kernel)
theorem sail9_20blk13 : Coverage 20 9 7000 2798 31500 62 89539487873082744 5069301 5174500 :=
  agree (xs:=[
    ⟨6971,62,5174499,108895871926267⟩]) sail9_20 (by decide +kernel)
theorem sail9_20Plan : ModePlan .std 20 9 :=
  assemble sail9_20 (Coverage.join sail9_20blk0 sail9_20blk13)
end Aster71.Swell
end

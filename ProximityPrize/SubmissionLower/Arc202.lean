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
theorem sail5_16 : Page .std 16 5 9000 4378 58500 108 80629633451440536 := by
  refine run_page (i:=165) (x:=553686) (xs:=[
    ⟨178,554627⟩,
    ⟨219,565426⟩,
    ⟨288,596325⟩,
    ⟨384,650325⟩,
    ⟨507,728767⟩,
    ⟨658,833958⟩,
    ⟨836,966810⟩,
    ⟨1042,1129115⟩,
    ⟨1275,1320464⟩,
    ⟨1536,1541530⟩,
    ⟨1824,1791038⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel
theorem sail5_16blk0 : Coverage 16 5 9000 4378 58500 108 80629633451440536 2097136 3747052 :=
  agree (xs:=[
    ⟨9133,180,2450517,231264656220682⟩,
    ⟨9255,171,2707781,246663458185425⟩,
    ⟨9369,163,2966210,262071039649983⟩,
    ⟨9441,154,3224075,277375320225714⟩,
    ⟨9571,149,3487763,293298726387536⟩,
    ⟨9513,136,3747051,308417447314101⟩]) sail5_16 (by decide +kernel)
theorem sail5_16Plan : ModePlan .std 16 5 :=
  assemble sail5_16 sail5_16blk0
end Aster71.Swell
end

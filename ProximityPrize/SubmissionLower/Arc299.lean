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
theorem sail10_9 : Page .std 9 10 7000 2614 31500 62 67756764389572176 := by
  refine run_page (i:=318) (x:=1032596) (xs:=[
    ⟨351,1035555⟩,
    ⟨451,1066060⟩,
    ⟨618,1147911⟩,
    ⟨851,1288012⟩,
    ⟨1152,1498988⟩,
    ⟨1519,1835128⟩,
    ⟨1953,2234600⟩,
    ⟨2453,2695858⟩,
    ⟨3021,3220436⟩,
    ⟨3655,3806318⟩,
    ⟨4356,4454335⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail10_9blk0 : Coverage 9 10 7000 2614 31500 62 67756764389572176 1179639 3390190 :=
  agree (xs:=[
    ⟨6021,80,1904035,62011216085490⟩,
    ⟨6096,76,2179203,64965884590052⟩,
    ⟨6160,74,2390839,67285958992250⟩,
    ⟨6205,72,2567631,69222197247796⟩,
    ⟨6254,71,2725382,70963240856952⟩,
    ⟨6296,70,2869986,72555955556897⟩,
    ⟨6333,69,3005976,74051139648810⟩,
    ⟨6364,68,3130391,75423865318394⟩,
    ⟨6390,67,3245347,76690791338932⟩,
    ⟨6432,67,3355554,77916637383151⟩,
    ⟨6349,62,3390189,78261147688676⟩]) sail10_9 (by decide +kernel)
theorem sail10_9Plan : ModePlan .std 9 10 :=
  assemble sail10_9 sail10_9blk0
end Aster71.Swell
end

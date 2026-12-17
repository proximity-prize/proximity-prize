import ProximityPrize.SubmissionLower.Numbers99

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 52000
noncomputable section
namespace Koala6980.Height2415
open Koala6971.HeightFactors

theorem stop99_0 (b:ℕ) (lo:1≤b) (hi:b≤17):
    fast99 (b-1) 2 (maxU99 0 b+1) ≤ req99 0 := by
  interval_cases b <;> decide +kernel

end Koala6980.Height2415
end

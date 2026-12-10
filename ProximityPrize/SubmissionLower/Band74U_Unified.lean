import ProximityPrize.SubmissionLower.MasterBridge6974
import ProximityPrize.SubmissionLower.Band74U_Count

/-!
# `Band74U_Unified` - Unified upper transition band `[2291, 2645]` for `ProtocolClaim 6974 251 798`

Discharges all 355 heights `2291 ≤ M.overhead ≤ 2645` (`A = 179,691`, `H = 33,833`)
against `windowBudget 2291 = 274,810,763,880,688,988` in the exact `WindowBound` interface
consumed by `Closing6974Middle` and `MasterBridge6974`.
-/

namespace Koala6974.Closing

/-- Unified upper transition band `[2291, 2645]` against `windowBudget 2291`. -/
theorem band74U_window : WindowBound 2291 2645 (windowBudget 2291) := by
  intro u D M Γ hFam hlo hhi
  rw [windowBudget_2291_eq]
  exact Band74U.Koala6974.Band74U.count M Γ hFam hlo hhi

end Koala6974.Closing

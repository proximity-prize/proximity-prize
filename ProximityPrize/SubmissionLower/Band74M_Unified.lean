import ProximityPrize.SubmissionLower.MasterBridge6974
import ProximityPrize.SubmissionLower.Band74M_Count

/-!
# `Band74M_Unified` - Unified bridge band `[2277, 2290]` for `ProtocolClaim 6974 251 798`

Discharges all 14 heights `2277 ≤ M.overhead ≤ 2290` (`A = 179,691`, `H = 33,833`)
against `windowBudget 2277 = 274810748965743957` in the exact `WindowBound` interface
consumed by `MasterBridge6974`, connecting Left Bank `[1, 2277]` seamlessly to
existing `Band74U [2291, 2645]`.
-/

namespace Koala6974.Closing

theorem windowBudget_2277_eq : windowBudget 2277 = 274810748965743957 := by
  unfold windowBudget anchorReserve; decide

/-- Unified bridge band `[2277, 2290]` against `windowBudget 2277`. -/
theorem band74M_window : WindowBound 2277 2290 (windowBudget 2277) := by
  intro u D M Γ hFam hlo hhi
  rw [windowBudget_2277_eq]
  exact Band74M.Koala6974.Band74M.count M Γ hFam hlo hhi

end Koala6974.Closing

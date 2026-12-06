import ProximityPrize.SubmissionLower.MasterBridge6973
import ProximityPrize.SubmissionLower.Band73L_Count

/-!
# `Band73L_Bridge` — LOW band `[2271, 2291]` in the shape `MasterBridge6973C2270` / `Closing6973LowMid` consume (C21-E)
Needs `Far6973FactorPrice -> Z6969Pack0422_73` (C22 re-point) to co-import the front/far closure with the band closure.
-/

namespace Koala6973.Closing

theorem windowBudget_2271_eq : windowBudget 2271 = 274812037902252315 := by
  unfold windowBudget anchorReserve; decide

/-- The low transition band `[2271, 2291]` against `windowBudget 2271`. -/
theorem band73L_window : WindowBound 2271 2291 (windowBudget 2271) := by
  intro u D M Γ hFam hlo hhi
  rw [windowBudget_2271_eq]
  exact LowBand.Koala6973.Band73L.count M Γ hFam hlo hhi

end Koala6973.Closing

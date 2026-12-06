import ProximityPrize.SubmissionLower.MasterBridge6973C2270
import ProximityPrize.SubmissionLower.Band73_Count

/-!
# `Band73_Bridge` — upper band `[2292, 2371]` in the shape `MasterBridge6973C2270` consumes (C22)

Final form (C9's `Z6969Pack0724_73` builds): proof through `Koala6973.Band73.count` (`Band73_Count`).

Assembly note: this module co-imports the front/low/far closure (`MasterBridge6973C2270`) and
the band closure. The former clash `Z6969Pack0422` / `Z6969Pack0422_73` (`TameBand`, 133671 vs
133693) is resolved by importing `Z6969Pack0422_73` in `Far6973FactorPrice` (C22).
-/

namespace Koala6973.Closing

theorem windowBudget_2292_eq : windowBudget 2292 = 274812061340023078 := by
  unfold windowBudget anchorReserve; decide

/-- The upper transition band `[2292, 2371]` against `windowBudget 2292`. -/
theorem band73_window : WindowBound 2292 2371 (windowBudget 2292) := by
  intro u D M Γ hFam hlo hhi
  rw [windowBudget_2292_eq]
  exact Koala6973.Band73.count M Γ hFam hlo hhi

end Koala6973.Closing

#print axioms Koala6973.Closing.band73_window

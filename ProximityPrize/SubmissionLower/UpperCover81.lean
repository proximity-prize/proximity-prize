import ProximityPrize.SubmissionLower.Band2581_Count
import ProximityPrize.SubmissionLower.Far6978Geometry
import ProximityPrize.SubmissionLower.MasterBridge6978

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option Elab.async false

namespace Koala6978.Closing

open Koala6978Front

/-- The high windows meet the remaining budget at their respective left endpoints. -/
theorem upperCover81 {u : Words} {D : Finset I} (M : AnchorModel u D)
    {Γ : Finset K} (F : AnchoredFamily M Γ)
    (lo : 2645 ≤ M.overhead) (hi : M.overhead ≤ 33969) :
    ∃ w : ℕ, (w : ℤ) ≤ M.overhead ∧ Γ.card ≤ windowBudget w := by
  have hM : M.overhead = P1.ModelAt.overhead M := rfl
  by_cases h : M.overhead ≤ 2799
  · exact ⟨2645, by omega, (Band2581.count_window M Γ F lo h).trans (by
      unfold windowBudget anchorReserve
      decide)⟩
  · exact ⟨2800, by omega, (Research6978.Far6978TerminalCount.count M F (by omega) hi).trans (by
      unfold windowBudget anchorReserve
      decide)⟩

end Koala6978.Closing

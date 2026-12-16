import ProximityPrize.SubmissionLower.MasterBridge6978
import ProximityPrize.SubmissionLower.Link08Window
import ProximityPrize.SubmissionLower.Far6978Geometry

/-! Combine the two high ranges. The lower ranges remain explicit hypotheses. -/
set_option autoImplicit false
namespace IRS88
open Koala6978.Closing ProximityPrize.Benchmark

theorem of_lower_windows
    (low : WindowBound 1 2400 274386548220733012)
    (middle : WindowBound 2401 2575 274767600000000000) :
    ProtocolClaim 6988 316 1003 := by
  apply protocol_of_positive_cover
  intro u D M Γ F lo hi
  by_cases a : M.overhead ≤ 2400
  · exact ⟨1, lo, (low u D M Γ F lo a).trans (by unfold windowBudget anchorReserve; decide)⟩
  by_cases b : M.overhead ≤ 2575
  · exact ⟨2401, by omega, (middle u D M Γ F (by omega) b).trans (by unfold windowBudget anchorReserve; decide)⟩
  by_cases c : M.overhead ≤ 2951
  · exact ⟨2576, by omega, (Koala6980.Link08.continuation u D M Γ F (show 2576 ≤ M.overhead by omega) c).trans
      (by unfold windowBudget anchorReserve; decide)⟩
  exact ⟨2952, by omega, (Research6978.Far6978TerminalCount.count M F (show 2952 ≤ M.overhead by omega) hi).trans
    (by unfold windowBudget anchorReserve; decide)⟩

#print axioms of_lower_windows
end IRS88

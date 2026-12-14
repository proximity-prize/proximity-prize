import ProximityPrize.SubmissionLower.TwoWindows6982
import ProximityPrize.SubmissionLower.Far6978Geometry
namespace Koala6978.Closing
open ProximityPrize.Benchmark

theorem claim_of_remaining_ranges
    (low : WindowBound 1 2367 lowBudget78)
    (mid : WindowBound 2512 2665 274793500000000000)
    (high : WindowBound 2666 2821 274793500000000000) :
    ProtocolClaim 6982 295 937 := by
  apply claim_of_two_windows low
  intro u D M Γ F lo hi
  by_cases h : M.overhead ≤ 2665
  · exact ⟨2512, lo, (mid u D M Γ F lo h).trans (by unfold windowBudget anchorReserve; decide)⟩
  by_cases h' : M.overhead ≤ 2821
  · exact ⟨2666, by omega, (high u D M Γ F (by omega) h').trans (by unfold windowBudget anchorReserve; decide)⟩
  have he : M.overhead = P1.ModelAt.overhead M := rfl
  exact ⟨2822, by omega, (Research6978.Far6978TerminalCount.count M F (by omega) hi).trans
    (by unfold windowBudget anchorReserve; decide)⟩

#print axioms claim_of_remaining_ranges
end Koala6978.Closing

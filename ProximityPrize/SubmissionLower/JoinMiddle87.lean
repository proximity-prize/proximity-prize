import ProximityPrize.SubmissionLower.JoinFar86
import ProximityPrize.SubmissionLower.Band2429_Count

namespace Koala6978.Closing
open ProximityPrize.Benchmark

theorem middle87 : WindowBound 2512 2665 274793500000000000 := by
  intro u D M Γ F lo hi
  exact Koala6978.Band2429.count_window M Γ F lo hi

theorem claim_after_middle87
    (low : WindowBound 1 2367 lowBudget78)
    (high : WindowBound 2666 2821 274793500000000000) :
    ProtocolClaim 6982 295 937 :=
  claim_of_remaining_ranges low middle87 high

#print axioms middle87
#print axioms claim_after_middle87
end Koala6978.Closing

import ProximityPrize.SubmissionLower.Finish14Window
import ProximityPrize.SubmissionLower.Band78A1_Count
import ProximityPrize.SubmissionLower.MasterBridge6978
import ProximityPrize.SubmissionLower.Link08Window
import ProximityPrize.SubmissionLower.Far6978Geometry

set_option autoImplicit false
set_option Elab.async false
namespace ProximityPrize.Benchmark
open Koala6978.Closing

/-- At agreement 179565 the low interval uses the joint degree and jet-index
bound. The next interval has its own ledger, followed by two-cut pricing
and the high terminal rectangles. -/
theorem candidate : ProtocolClaim 6987 751 2384 := by
  apply protocol_of_positive_cover
  intro u D M Γ F lo hi
  by_cases h : M.overhead ≤ 2413
  · exact ⟨1, lo, (Koala6979.Finish14.through2415 u D M Γ F lo h).trans (by
      unfold windowBudget anchorReserve
      decide)⟩
  have hM : M.overhead = P1.ModelAt.overhead M := rfl
  by_cases h' : M.overhead ≤ 2559
  · exact ⟨2414, by omega, (Koala6978.Band78A1.count_window M Γ F (by omega) h').trans (by
      unfold windowBudget anchorReserve
      decide)⟩
  by_cases h'' : M.overhead ≤ 2934
  · exact ⟨2560, by omega, (Koala6980.Link08.continuation u D M Γ F (by omega) h'').trans (by
      unfold windowBudget anchorReserve
      decide)⟩
  exact ⟨2935, by omega, (Research6978.Far6978TerminalCount.count M F (by omega) hi).trans (by
    unfold windowBudget anchorReserve
    decide)⟩

end ProximityPrize.Benchmark

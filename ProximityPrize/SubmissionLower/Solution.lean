import ProximityPrize.SubmissionLower.Upper2516
import ProximityPrize.SubmissionLower.Band78A1_Count
import ProximityPrize.SubmissionLower.Low6978Below2324

set_option autoImplicit false
set_option Elab.async false
namespace ProximityPrize.Benchmark
open Koala6978.Closing

/-- Radius 295/937, agreement 179613. Combine the low seed bound with
the 2363–2515 rescue ledger and the three upper windows. -/
theorem candidate : ProtocolClaim 6982 295 937 := by
  apply protocol_of_positive_cover
  intro u D M Γ F lo hi
  by_cases h : M.overhead ≤ 2362
  · exact ⟨1, lo, windowBudget_1_eq.symm ▸
      Koala6978.LowBelow2324.lowWindow2324 u D M Γ F lo h⟩
  have hM : M.overhead = P1.ModelAt.overhead M := rfl
  by_cases h' : M.overhead ≤ 2515
  · exact ⟨2363, by omega, (Koala6978.Band78A1.count_window M Γ F (by omega) h').trans (by
      unfold windowBudget anchorReserve
      decide)⟩
  · exact cover2516 M F (by omega) hi
end ProximityPrize.Benchmark

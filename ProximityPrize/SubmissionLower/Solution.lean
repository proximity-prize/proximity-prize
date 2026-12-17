import ProximityPrize.SubmissionLower.Front93
import ProximityPrize.SubmissionLower.Far6978Geometry
import ProximityPrize.SubmissionLower.Low94Window
import ProximityPrize.SubmissionLower.Link08Window
import ProximityPrize.SubmissionLower.Band78A1_Count

/- The central, linked and far estimates are from gunjoh001, Apache-2.0,
   a4638b2f-1323-4d6f-8731-2bfc6a1b78b6, revision 89e28740.
   Our low estimate covers through 2403 with our scalar list certificate. -/
set_option autoImplicit false
namespace ProximityPrize.Benchmark
open Koala6993.Closing

theorem candidate : ProtocolClaim 6994 518 1643 := by
  refine assembled_of_front_and_windows front ?_ ?_ ?_ ?_ ?_
  · intro u D M Γ F lo hi
    exact (Koala6994.LowWindow.priced M F lo hi).trans (by decide)
  · intro u D M Γ F lo hi
    exact (Koala6978.Band78A1.count_window M Γ F (by omega) (by omega)).trans (by decide)
  · intro u D M Γ F lo hi
    exact (Koala6978.Band78A1.count_window M Γ F (by omega) (by omega)).trans (by decide)
  · intro u D M Γ F lo hi
    exact (Koala6980.Link08.continuation u D M Γ F lo hi).trans (by decide)
  · intro u D M Γ F lo hi
    exact (Research6978.Far6978TerminalCount.count M F lo hi).trans (by decide)

#print axioms candidate
end ProximityPrize.Benchmark

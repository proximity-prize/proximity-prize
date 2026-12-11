import ProximityPrize.SubmissionLower.Band74U_Unified
import ProximityPrize.SubmissionLower.ZararLow74Compact

namespace ProximityPrize.Benchmark
open Koala6974.Closing

theorem candidate : ProtocolClaim 6974 251 798 := by
  apply protocol_of_positive_cover
  apply bandCover_split 1 2291 2645
  · apply bandCover_of_window 1 2290
    intro u del M Γ F hmin hmax
    exact (Zarar6974.Low.below_2350 M Γ F hmin (le_trans hmax (by decide))).trans (by decide)
  · exact bandCover_of_window 2291 2645 band74U_window

end ProximityPrize.Benchmark

import ProximityPrize.SubmissionLower.Finish14Window
import ProximityPrize.SubmissionLower.Join91
import ProximityPrize.SubmissionLower.MasterBridge6978
import ProximityPrize.SubmissionLower.Link08Window
import ProximityPrize.SubmissionLower.Far6978Geometry

set_option autoImplicit false
set_option Elab.async false

namespace ProximityPrize.Benchmark
open Koala6978.Closing

theorem candidate : ProtocolClaim 6991 133 422 := by
  apply protocol_of_positive_cover
  intro u D M Γ F lo hi
  by_cases low : M.overhead ≤ 2389
  · exact ⟨1, lo, (Koala6979.Finish14.through2415 u D M Γ F lo low).trans (by
      unfold windowBudget anchorReserve
      decide)⟩
  by_cases mid : M.overhead ≤ 2619
  · exact ⟨2390, by omega, (middle91 u D M Γ F (show 2390 ≤ M.overhead by omega) mid).trans (by
      unfold windowBudget anchorReserve
      decide)⟩
  by_cases linked : M.overhead ≤ 3017
  · exact ⟨2620, by omega, (Koala6980.Link08.continuation u D M Γ F (show 2620 ≤ M.overhead by omega) linked).trans (by
      unfold windowBudget anchorReserve
      decide)⟩
  exact ⟨3018, by omega, (Research6978.Far6978TerminalCount.count M F (show 3018 ≤ M.overhead by omega) hi).trans (by
    unfold windowBudget anchorReserve
    decide)⟩

#print axioms candidate

end ProximityPrize.Benchmark

import ProximityPrize.SubmissionLower.MasterBridge6978
import ProximityPrize.SubmissionLower.Link08Window
import ProximityPrize.SubmissionLower.Far6978Geometry
import ProximityPrize.SubmissionLower.Finish14Window
import ProximityPrize.SubmissionLower.Band78A1_Count

/-! Combine the two high ranges. The lower ranges remain explicit hypotheses. -/
set_option autoImplicit false
namespace IRS90
open Koala6978.Closing ProximityPrize.Benchmark

theorem of_lower_windows
    (low : WindowBound 1 2401 274547642672309735)
    (middle : WindowBound 2402 2612 274758700000000000) :
    ProtocolClaim 6990 652 2069 := by
  apply protocol_of_positive_cover
  intro u D M Γ F lo hi
  by_cases a : M.overhead ≤ 2401
  · exact ⟨1, lo, (low u D M Γ F lo a).trans (by unfold windowBudget anchorReserve; decide)⟩
  by_cases b : M.overhead ≤ 2612
  · exact ⟨2402, by omega, (middle u D M Γ F (by omega) b).trans (by unfold windowBudget anchorReserve; decide)⟩
  by_cases c : M.overhead ≤ 2994
  · exact ⟨2613, by omega, (Koala6980.Link08.continuation u D M Γ F (show 2613 ≤ M.overhead by omega) c).trans
      (by unfold windowBudget anchorReserve; decide)⟩
  exact ⟨2995, by omega, (Research6978.Far6978TerminalCount.count M F (show 2995 ≤ M.overhead by omega) hi).trans
    (by unfold windowBudget anchorReserve; decide)⟩

#print axioms of_lower_windows
end IRS90

/- Builds on gunjoh001's PR824 and PR826. Low and middle results from gunjoh001's
   PR829 (d4cc60c3bc08986043f0984de5e8124b35f90cf5). Uses our alternate scalar
   certificate and upper windows beginning at 2613 and 2995. -/
set_option autoImplicit false
set_option Elab.async false
namespace ProximityPrize.Benchmark

theorem candidate : ProtocolClaim 6990 652 2069 := by
  apply IRS90.of_lower_windows Koala6979.Finish14.through2415
  intro u D M Γ F lo hi
  exact Koala6978.Band78A1.count_window M Γ F lo (show M.overhead ≤ 2619 by omega)

#print axioms candidate
end ProximityPrize.Benchmark

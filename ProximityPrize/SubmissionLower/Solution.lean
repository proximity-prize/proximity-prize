import ProximityPrize.SubmissionLower.MasterBridge6972
import ProximityPrize.SubmissionLower.Low6972Below2282
import ProximityPrize.SubmissionLower.Band2283_Count
import ProximityPrize.SubmissionLower.Band2316_Count
import ProximityPrize.SubmissionLower.M6972MiddleWindow

set_option Elab.async false

theorem ProximityPrize.Benchmark.candidate :
    ProximityPrize.Benchmark.ProtocolClaim 6972 411 1307 := by
  refine Koala6972.Closing.protocol_of_four_windows ?_ ?_ ?_ ?_
  · intro _ _ M _ F lo hi
    exact Koala6972.LowBelow2282.below_2282 M F lo hi
  · intro _ _ M Γ F lo hi
    exact Koala6972.Band2283.count M Γ F lo hi
  · intro _ _ M Γ F lo hi
    exact Koala6972.Band2316.count M Γ F lo hi
  · intro u D M Γ F lo hi
    exact Koala6972.MiddleWindow.MiddleWindow2600 u D M Γ F lo hi

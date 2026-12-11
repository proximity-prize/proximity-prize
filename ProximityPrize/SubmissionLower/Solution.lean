import ProximityPrize.SubmissionLower.MasterBridge6975
import ProximityPrize.SubmissionLower.Low6976Below2350
import ProximityPrize.SubmissionLower.Band2351_Count
import ProximityPrize.SubmissionLower.Band2371_Count
import ProximityPrize.SubmissionLower.Band2429_Count
import ProximityPrize.SubmissionLower.Band2581_Count

set_option Elab.async false

theorem ProximityPrize.Benchmark.candidate :
    ProximityPrize.Benchmark.ProtocolClaim 6975 218 693 := by
  refine Koala6975.Closing.protocol_of_five_windows
    Koala6975.LowBelow2350.lowWindow2350
    (fun _ _ M Γ F lo hi => Koala6976.Band2351.count_window M Γ (Koala6975.Closing.liftFamily75to76 F) lo hi)
    (Koala6975.Closing.windowBound_of_6977 fun _ _ M Γ F lo hi =>
      Koala6977.Band2371.count_window M Γ F lo hi)
    (Koala6975.Closing.windowBound_of_6977 fun _ _ M Γ F lo hi =>
      Koala6978.Band2429.count_window M Γ F lo hi)
    (Koala6975.Closing.windowBound_of_6977 fun _ _ M Γ F lo hi =>
      Koala6978.Band2581.count_window M Γ F lo hi)

#print axioms ProximityPrize.Benchmark.candidate

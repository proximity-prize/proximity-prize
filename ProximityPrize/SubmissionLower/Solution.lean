import ProximityPrize.SubmissionLower.MasterBridge6977
import ProximityPrize.SubmissionLower.Low6977Below2370
import ProximityPrize.SubmissionLower.Band2351_Count
import ProximityPrize.SubmissionLower.Band2429_Count
import ProximityPrize.SubmissionLower.Band2581_Count

set_option Elab.async false

/-- KoalaBear soundness candidate for the 69.77-bit target.
    The upper two windows are unchanged from the public baseline. -/
theorem ProximityPrize.Benchmark.candidate :
    ProximityPrize.Benchmark.ProtocolClaim 6977 174 553 := by
  refine Koala6977.Closing.protocol_of_four_windows
    Koala6977.LowBelow2370.lowWindow2370
    Koala6977.Closing.band2371_checked
    (fun _ _ M Γ F lo hi => Koala6978.Band2429.count_window M Γ F lo hi)
    (fun _ _ M Γ F lo hi => Koala6978.Band2581.count_window M Γ F lo hi)


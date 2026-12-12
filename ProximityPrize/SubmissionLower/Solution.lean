import ProximityPrize.SubmissionLower.MasterBridge6977
import ProximityPrize.SubmissionLower.Low6977Below2370
import ProximityPrize.SubmissionLower.Band2371_Count
import ProximityPrize.SubmissionLower.Band2429_Count
import ProximityPrize.SubmissionLower.Band2581_Count

set_option Elab.async false

/- Join the shadow filtration below 2371 to the independent 2371–2428
   count. All four windows use the same 179662 agreement threshold.
   No transformation of a family to the 179672 threshold is needed. -/
theorem ProximityPrize.Benchmark.candidate :
    ProximityPrize.Benchmark.ProtocolClaim 6977 174 553 :=
  Koala6977.Closing.protocol_of_four_windows
    Koala6977.LowBelow2370.lowWindow2370
    (fun _ _ M Γ F lo hi => Koala6977.Band2371.count_window M Γ F lo hi)
    (fun _ _ M Γ F lo hi => Koala6978.Band2429.count_window M Γ F lo hi)
    (fun _ _ M Γ F lo hi => Koala6978.Band2581.count_window M Γ F lo hi)

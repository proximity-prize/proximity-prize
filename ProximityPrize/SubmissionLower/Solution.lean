import ProximityPrize.SubmissionLower.MasterBridge7000
import ProximityPrize.SubmissionLower.Finish14Window7000
import ProximityPrize.SubmissionLower.Complete7049
import ProximityPrize.SubmissionLower.Far7000Geometry
import ProximityPrize.SubmissionLower.IsolatedJet22J7014

set_option autoImplicit false
set_option Elab.async false

namespace ProximityPrize.Benchmark

/-- KoalaBear IRS reduction at 482/1519. The three ranges of positive overhead are
1 through 390, 391 through 4143, and 4144 through 35289. Agreement 178963 gives 83181 errors.
Based on patternrecognition9-del’s 70.19 proof (e7c1473d), including RKursatV’s
short-range construction and jonashertner’s four-cap estimates. -/
theorem candidate : ProtocolClaim 7049 482 1519 :=
  Koala7000.Closing.protocol_of_three_bands
    Koala7000.Closing.low_window_7000
    (Koala7049.middle_window
      Koala7014.IsolatedJet22J.isolated_jet_22J_7014)
    Koala7000.Closing.far_window_7000

end ProximityPrize.Benchmark

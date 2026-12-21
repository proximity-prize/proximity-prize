import ProximityPrize.SubmissionLower.MasterBridge7000
import ProximityPrize.SubmissionLower.Finish14Window7000
import ProximityPrize.SubmissionLower.Combined7059
import ProximityPrize.SubmissionLower.Far7000Geometry
import ProximityPrize.SubmissionLower.IsolatedJet22J7014

set_option autoImplicit false
set_option Elab.async false

namespace ProximityPrize.Benchmark

/-- KoalaBear IRS reduction at 203/639. The three ranges of positive overhead are
1 through 215, 216 through 4351, and 4352 through 35483. Agreement 178866 gives 83278 errors.
Based on patternrecognition9-del’s 70.19 proof (e7c1473d), including RKursatV’s
short-range construction and jonashertner’s four-cap estimates. -/
theorem candidate : ProtocolClaim 7059 203 639 :=
  Koala7000.Closing.protocol_of_three_bands
    Koala7000.Closing.low_window_7000
    (Koala7054.middle_window
      Koala7014.IsolatedJet22J.isolated_jet_22J_7014)
    Koala7000.Closing.far_window_7000

end ProximityPrize.Benchmark

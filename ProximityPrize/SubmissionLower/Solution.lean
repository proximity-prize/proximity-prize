import ProximityPrize.SubmissionLower.MasterBridge7000
import ProximityPrize.SubmissionLower.Finish14Window7000
import ProximityPrize.SubmissionLower.MiddleWindow7000
import ProximityPrize.SubmissionLower.Far7000Geometry
import ProximityPrize.SubmissionLower.IsolatedJet22J7014

set_option autoImplicit false
set_option Elab.async false

namespace ProximityPrize.Benchmark

/-- KoalaBear IRS reduction at 419/1322. The three ranges of positive overhead are
1 through 390, 391 through 3934, and 3935 through 35095. Agreement 179060 gives 83084 errors.
The current argument extends my 70.34 construction through fractional surface counts,
projection of exceptional factors and a joint bound for rank three. It descends from
patternrecognition9-del’s 70.19 proof (e7c1473d), including RKursatV’s
short-range construction and jonashertner’s four-cap estimates. -/
theorem candidate : ProtocolClaim 7039 419 1322 :=
  Koala7000.Closing.protocol_of_three_bands
    Koala7000.Closing.low_window_7000
    (Koala7000.MiddleWindow7000.middle_window_3215
      Koala7014.IsolatedJet22J.isolated_jet_22J_7014)
    Koala7000.Closing.far_window_7000

end ProximityPrize.Benchmark

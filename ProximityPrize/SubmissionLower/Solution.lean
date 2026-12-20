import ProximityPrize.SubmissionLower.MasterBridge7000
import ProximityPrize.SubmissionLower.Finish14Window7000
import ProximityPrize.SubmissionLower.MiddleWindow7000
import ProximityPrize.SubmissionLower.Far7000Geometry
import ProximityPrize.SubmissionLower.IsolatedJet22J7014

set_option autoImplicit false
set_option Elab.async false

namespace ProximityPrize.Benchmark

/-- KoalaBear IRS reduction at 84/265 (70.40 bits). The three ranges of positive overhead are
1 through 390, 391 through 3951, and 3952 through 35115. Agreement 179050 gives 83094 errors.
Builds on @eylonyogev’s 70.39 (PR #867, 2eb6dd5a-cf3a-4b8d-beac-f24d4c77b802) and 70.29
(PR #865, d21263ac-784b-4019-8989-905bdece507f) architectures, descending from
patternrecognition9-del’s 70.19 proof (e7c1473d), RKursatV’s short-range construction,
and jonashertner’s four-cap estimates. -/
theorem candidate : ProtocolClaim 7040 84 265 :=
  Koala7000.Closing.protocol_of_three_bands
    Koala7000.Closing.low_window_7000
    (Koala7000.MiddleWindow7000.middle_window_3215
      Koala7014.IsolatedJet22J.isolated_jet_22J_7014)
    Koala7000.Closing.far_window_7000

end ProximityPrize.Benchmark

import ProximityPrize.SubmissionLower.MasterBridge7000
import ProximityPrize.SubmissionLower.Finish14Window7000
import ProximityPrize.SubmissionLower.MiddleWindow7000
import ProximityPrize.SubmissionLower.Far7000Geometry
import ProximityPrize.SubmissionLower.IsolatedJet22J7000

set_option autoImplicit false
set_option Elab.async false

namespace ProximityPrize.Benchmark

-- Adapted from RKursatV’s public 70.11 proof (6988bd4f).
/-- Certified 70.12-bit KoalaBear^6 IRS reduction lower bound at radius 430/1361
(agreement 179322, errors 82822). The three overhead ranges are [1, 1608],
[1609, 3375] and [3376, 34571]. -/
theorem candidate : ProtocolClaim 7012 430 1361 :=
  Koala7000.Closing.protocol_of_three_bands
    Koala7000.Closing.low_window_7000
    (Koala7000.MiddleWindow7000.middle_window_3215
      Koala7000.IsolatedJet22J.isolated_jet_22J_7000)
    Koala7000.Closing.far_window_7000

end ProximityPrize.Benchmark

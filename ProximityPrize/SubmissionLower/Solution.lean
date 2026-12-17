import ProximityPrize.SubmissionLower.MasterBridge7000
import ProximityPrize.SubmissionLower.Finish14Window7000
import ProximityPrize.SubmissionLower.MiddleWindow7000
import ProximityPrize.SubmissionLower.Far7000Geometry
import ProximityPrize.SubmissionLower.IsolatedJet22J7000

set_option autoImplicit false
set_option Elab.async false

namespace ProximityPrize.Benchmark

/-- Certified 70.11-bit KoalaBear^6 IRS reduction lower bound at radius 2417/7651
(agreement 179332, errors 82812). The three overhead ranges are [1, 1640],
[1641, 3353] and [3354, 34551]. -/
theorem candidate : ProtocolClaim 7011 2417 7651 :=
  Koala7000.Closing.protocol_of_three_bands
    Koala7000.Closing.low_window_7000
    (Koala7000.MiddleWindow7000.middle_window_3215
      Koala7000.IsolatedJet22J.isolated_jet_22J_7000)
    Koala7000.Closing.far_window_7000

end ProximityPrize.Benchmark

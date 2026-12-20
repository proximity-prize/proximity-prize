import ProximityPrize.SubmissionLower.Anchor25QCert
import ProximityPrize.SubmissionLower.MasterBridge7000
import ProximityPrize.SubmissionLower.Finish14Window7000
import ProximityPrize.SubmissionLower.MiddleWindow7000
import ProximityPrize.SubmissionLower.Far7000Geometry
import ProximityPrize.SubmissionLower.IsolatedJet22J7014

set_option autoImplicit false
set_option Elab.async false

namespace ProximityPrize.Benchmark

/-- KoalaBear IRS reduction at 284/897. The three ranges of positive overhead are
1 through 858, 859 through 3747, and 3748 through 34921. Agreement 179147 gives 82997 errors.
Extends eylonyogev’s public 70.29 attempt (d21263ac), including its prior proofs and citations. The scalar interpolation uses a rectangular rank cover. -/
theorem candidate : ProtocolClaim 7030 284 897 :=
  Koala7000.Closing.protocol_of_three_bands
    Koala7000.Closing.low_window_7000
    (Koala7000.MiddleWindow7000.middle_window_3215
      Koala7000.Anchor25QCert.certifiedProfiles
      Koala7014.IsolatedJet22J.isolated_jet_22J_7014)
    Koala7000.Closing.far_window_7000

end ProximityPrize.Benchmark

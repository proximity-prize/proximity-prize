import ProximityPrize.SubmissionLower.Anchor25QCert
import ProximityPrize.SubmissionLower.MasterBridge7000
import ProximityPrize.SubmissionLower.Finish14Window7000
import ProximityPrize.SubmissionLower.MiddleWindow7000
import ProximityPrize.SubmissionLower.Far7000Geometry
import ProximityPrize.SubmissionLower.IsolatedJet22J7014

set_option autoImplicit false
set_option Elab.async false

namespace ProximityPrize.Benchmark

/-- KoalaBear IRS reduction at 170/537. The three ranges of positive overhead are
1 through 900, 901 through 3726, and 3727 through 34901. Agreement 179157 gives 82987 errors.
Extends the 70.24 weighted count (675569c4), based on patternrecognition9-del’s
70.19 proof and the earlier work of RKursatV and jonashertner. -/
theorem candidate : ProtocolClaim 7029 170 537 :=
  Koala7000.Closing.protocol_of_three_bands
    Koala7000.Closing.low_window_7000
    (Koala7000.MiddleWindow7000.middle_window_3215
      Koala7000.Anchor25QCert.certifiedProfiles
      Koala7014.IsolatedJet22J.isolated_jet_22J_7014)
    Koala7000.Closing.far_window_7000

end ProximityPrize.Benchmark

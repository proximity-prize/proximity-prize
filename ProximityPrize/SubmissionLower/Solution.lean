import ProximityPrize.SubmissionLower.MasterBridge7000
import ProximityPrize.SubmissionLower.Finish14Window7000
import ProximityPrize.SubmissionLower.Complete7049
import ProximityPrize.SubmissionLower.Far7000Geometry
import ProximityPrize.SubmissionLower.IsolatedJet22J7014

set_option autoImplicit false
set_option Elab.async false

namespace ProximityPrize.Benchmark

/-- KoalaBear IRS reduction at 139/438 (70.50 bits). The three ranges of positive overhead are
1 through 390, 391 through 4164, and 4165 through 35309. Agreement 178953 gives 83191 errors.
Builds on eylonyogev's 70.49 proof (PR #871) and patternrecognition9-del's 70.19 proof
(e7c1473d), including RKursatV's short-range construction and jonashertner's four-cap estimates,
extended with the hybrid Hodge mode-1 bound and 3D reserve peeling. -/
theorem candidate : ProtocolClaim 7050 139 438 :=
  Koala7000.Closing.protocol_of_three_bands
    Koala7000.Closing.low_window_7000
    (Koala7049.middle_window
      Koala7014.IsolatedJet22J.isolated_jet_22J_7014)
    Koala7000.Closing.far_window_7000

end ProximityPrize.Benchmark

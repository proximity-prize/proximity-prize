import ProximityPrize.SubmissionLower.MasterBridge7000
import ProximityPrize.SubmissionLower.Finish14Window7000
import ProximityPrize.SubmissionLower.MiddleWindow7000
import ProximityPrize.SubmissionLower.Far7000Geometry
import ProximityPrize.SubmissionLower.IsolatedJet22J7014

set_option autoImplicit false
set_option Elab.async false

namespace ProximityPrize.Benchmark

/-- KoalaBear IRS reduction at 137/432. The three ranges of positive overhead are
1 through 150, 151 through 4040, and 4041 through 35193. Agreement 179011 gives 83133 errors.
This extends my 70.39 reduction with a graph count in five variables for surface
multiplicities and a simultaneous escape bound for the two seed derivatives.
The original proof is patternrecognition9-del’s 70.19 proof (e7c1473d), including RKursatV’s
short-range construction and jonashertner’s four-cap estimates. -/
theorem candidate : ProtocolClaim 7044 137 432 :=
  Koala7000.Closing.protocol_of_three_bands
    Koala7000.Closing.low_window_7000
    (Koala7000.MiddleWindow7000.middle_window_3215
      Koala7014.IsolatedJet22J.isolated_jet_22J_7014)
    Koala7000.Closing.far_window_7000

end ProximityPrize.Benchmark

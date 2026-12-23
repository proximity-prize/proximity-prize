import ProximityPrize.SubmissionLower.MasterBridge7000
import ProximityPrize.SubmissionLower.Finish14Window7000
import ProximityPrize.SubmissionLower.Combined7059
import ProximityPrize.SubmissionLower.Far7000Geometry
import ProximityPrize.SubmissionLower.IsolatedJet22J7014

set_option autoImplicit false
set_option Elab.async false

namespace ProximityPrize.Benchmark

/-- KoalaBear IRS reduction at 409/1287 (score 7062). The three ranges of positive overhead are
1 through 215, 216 through 4527, and 4528 through 35541. Agreement 178837 gives 83307 errors.
Extends the 70.60 proof with decoupled suite checkpoints, minimal-polynomial Frobenius-graph
isolation, tightened quadratic layer overhead, multi-strip WindowCover schedules across 28
parallel rank bands (401 through 3684), and an extended planar window (3685 through 4569).
Based on patternrecognition9-del's 70.19 proof (e7c1473d), including RKursatV's
short-range construction and jonashertner's four-cap estimates. -/
theorem candidate : ProtocolClaim 7062 409 1287 :=
  Koala7000.Closing.protocol_of_three_bands
    Koala7000.Closing.low_window_7000
    (Koala7054.middle_window
      Koala7014.IsolatedJet22J.isolated_jet_22J_7014)
    Koala7000.Closing.far_window_7000

end ProximityPrize.Benchmark

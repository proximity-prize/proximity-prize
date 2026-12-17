import ProximityPrize.SubmissionLower.MasterBridge7000
import ProximityPrize.SubmissionLower.Finish14Window7000
import ProximityPrize.SubmissionLower.MiddleWindow7000
import ProximityPrize.SubmissionLower.Far7000Geometry
import ProximityPrize.SubmissionLower.IsolatedJet22J7000

set_option autoImplicit false
set_option Elab.async false

namespace ProximityPrize.Benchmark

/-- Certified 70.00-bit KoalaBear^6 IRS reduction lower bound at radius 230/729
(agreement 179438, errors 82706). Low overheads [1, 1640] are closed by joint
degree/contact bounds; middle overheads [1641, 3215] by two-pole floor-before-Frobenius
cascades coupled with tame Hirzebruch-Jung resolution, Castelnuovo contraction,
Cech Hodge index, and isolated-jet bounds; high overheads [3216, 34339] by terminal
geometric rectangles. -/
theorem candidate : ProtocolClaim 7000 230 729 :=
  Koala7000.Closing.protocol_of_three_bands
    Koala7000.Closing.low_window_7000
    (Koala7000.MiddleWindow7000.middle_window_3215
      Koala7000.IsolatedJet22J.isolated_jet_22J_7000)
    Koala7000.Closing.far_window_7000

end ProximityPrize.Benchmark

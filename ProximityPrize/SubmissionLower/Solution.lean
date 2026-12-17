import ProximityPrize.SubmissionLower.MasterBridge7000
import ProximityPrize.SubmissionLower.Finish14Window7000
import ProximityPrize.SubmissionLower.MiddleWindow7000
import ProximityPrize.SubmissionLower.Far7000Geometry
import ProximityPrize.SubmissionLower.IsolatedJet22J7014

set_option autoImplicit false
set_option Elab.async false

namespace ProximityPrize.Benchmark

/-- Certified 70.14-bit KoalaBear^6 IRS reduction lower bound at radius 432/1367
(agreement 179302, errors 82842). Low overheads [1, 700] are closed by joint
degree/contact bounds; middle overheads [701, 3521] by 4-cap two-pole floor-before-Frobenius
cascades with Stage-1 reverse cofactor assignment, adaptive 3-tier 1-pole quotients with
index-2 bonus, tame Hirzebruch-Jung resolution, Castelnuovo contraction, Mode-1 Cech Hodge
index, and 4-cap isolated-jet bounds; high overheads [3522, 34611] by terminal geometric
rectangles. -/
theorem candidate : ProtocolClaim 7014 432 1367 :=
  Koala7000.Closing.protocol_of_three_bands
    Koala7000.Closing.low_window_7000
    (Koala7000.MiddleWindow7000.middle_window_3215
      Koala7014.IsolatedJet22J.isolated_jet_22J_7014)
    Koala7000.Closing.far_window_7000

end ProximityPrize.Benchmark

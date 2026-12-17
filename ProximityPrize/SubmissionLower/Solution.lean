import ProximityPrize.SubmissionLower.MasterBridge7000
import ProximityPrize.SubmissionLower.Finish14Window7000
import ProximityPrize.SubmissionLower.MiddleWindow7000
import ProximityPrize.SubmissionLower.Far7000Geometry
import ProximityPrize.SubmissionLower.IsolatedJet22J7014

set_option autoImplicit false
set_option Elab.async false

namespace ProximityPrize.Benchmark

/-- Certified 70.15-bit KoalaBear^6 IRS reduction lower bound at radius 439/1389
(agreement 179293, errors 82851). Low overheads [1, 975] are closed by joint
degree/contact bounds; middle overheads [976, 3542] by 4-cap two-pole floor-before-Frobenius
cascades with Stage-1 reverse cofactor assignment, adaptive 3-tier 1-pole quotients with
index-2 bonus, tame Hirzebruch-Jung resolution, Castelnuovo contraction, Mode-1 Cech Hodge
index, and 4-cap isolated-jet bounds; high overheads [3543, 34629] by terminal geometric
rectangles. -/
theorem candidate : ProtocolClaim 7015 439 1389 :=
  Koala7000.Closing.protocol_of_three_bands
    Koala7000.Closing.low_window_7000
    (Koala7000.MiddleWindow7000.middle_window_3215
      Koala7014.IsolatedJet22J.isolated_jet_22J_7014)
    Koala7000.Closing.far_window_7000

end ProximityPrize.Benchmark

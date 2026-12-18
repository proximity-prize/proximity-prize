import ProximityPrize.SubmissionLower.MasterBridge7000
import ProximityPrize.SubmissionLower.Finish14Window7000
import ProximityPrize.SubmissionLower.MiddleWindow7000
import ProximityPrize.SubmissionLower.Far7000Geometry
import ProximityPrize.SubmissionLower.IsolatedJet22J7014

set_option autoImplicit false
set_option Elab.async false

namespace ProximityPrize.Benchmark

/-- Certified 70.19-bit KoalaBear^6 IRS reduction lower bound at radius 443/1401
(agreement 179254, errors 82890). Low overheads [1, 975] are closed by joint
degree/contact bounds; middle overheads [976, 3517] by 4-cap two-pole floor-before-Frobenius
cascades with Stage-1 reverse cofactor assignment, adaptive 3-tier 1-pole quotients with
index-2 bonus, tame Hirzebruch-Jung resolution, Castelnuovo contraction, Mode-1 Cech Hodge
index, and 4-cap isolated-jet bounds; high overheads [3518, 34707] by terminal geometric
rectangles, including the short-window construction of RKursatV
(6235e6d6-824c-4261-ba34-5b5b8fb9b73b) for 3518 through 3630. -/
theorem candidate : ProtocolClaim 7019 443 1401 :=
  Koala7000.Closing.protocol_of_three_bands
    Koala7000.Closing.low_window_7000
    (Koala7000.MiddleWindow7000.middle_window_3215
      Koala7014.IsolatedJet22J.isolated_jet_22J_7014)
    Koala7000.Closing.far_window_7000

end ProximityPrize.Benchmark

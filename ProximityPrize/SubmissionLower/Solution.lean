import ProximityPrize.SubmissionLower.Closing7004
import ProximityPrize.SubmissionLower.Anchor25QCertG3

set_option autoImplicit false

namespace ProximityPrize.Benchmark

/-- Certified 70.04-bit KoalaBear^6 IRS reduction lower bound at radius 1517/4806
(agreement 179400, errors 82744). Low overheads [1, 1640] are closed by joint
degree/contact bounds, middle overheads [1641, 3290] by two-pole floor-before-Frobenius
cascades coupled with tame Hirzebruch-Jung resolution, Castelnuovo contraction,
Cech Hodge index, and isolated-jet bounds, and high overheads [3291, 34415] by terminal
geometric rectangles. -/
theorem candidate : ProtocolClaim 7004 1517 4806 :=
  Koala7000.Closing.protocol_of_quotient_checks Koala7000.Anchor25QCert.groupChecks7004

end ProximityPrize.Benchmark

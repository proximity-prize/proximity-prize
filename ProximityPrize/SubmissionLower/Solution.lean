import ProximityPrize.SubmissionLower.MiddleCompletion7040
import ProximityPrize.SubmissionLower.ScopedHighTailRatedBanks7040

set_option autoImplicit false
set_option Elab.async false

namespace ProximityPrize.Benchmark

/-- A 70.40-bit soundness certificate for KoalaBear IRS reduction at radius 84/265. -/
theorem candidate : ProtocolClaim 7040 84 265 :=
  protocol_7040_of_high_tail
    (Koala7039.scoped_high_tail_mounted Koala7014.IsolatedJet22J.isolated_jet_22J_7014)

#print axioms candidate

end ProximityPrize.Benchmark

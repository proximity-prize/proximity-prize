import ProximityPrize.Benchmark.BinaryTargetLower
import ProximityPrize.SubmissionBinaryLower.ScalarComplete6408
set_option Elab.async false

namespace ProximityPrize.Benchmark.Binary

/-- The binary 64.08-bit certificate at radius 78,705,137 / 2^28. -/
theorem candidate : ProtocolClaim 6408 78705137 268435456 :=
  ProximityPrize.SubmissionBinaryLower.B6408ScalarComplete.protocol_6408

end ProximityPrize.Benchmark.Binary

#print axioms ProximityPrize.Benchmark.Binary.candidate

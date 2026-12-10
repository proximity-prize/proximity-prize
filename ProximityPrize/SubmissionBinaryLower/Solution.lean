import ProximityPrize.Benchmark.BinaryTargetLower
import ProximityPrize.SubmissionBinaryLower.ProtocolComplete6409
set_option Elab.async false

namespace ProximityPrize.Benchmark.Binary

/-- The binary 64.09-bit certificate at radius 78,715,411 / 2^28. -/
theorem candidate : ProtocolClaim 6409 78715411 268435456 :=
  ProximityPrize.SubmissionBinaryLower.B6409ProtocolComplete.protocol_6409

end ProximityPrize.Benchmark.Binary

#print axioms ProximityPrize.Benchmark.Binary.candidate

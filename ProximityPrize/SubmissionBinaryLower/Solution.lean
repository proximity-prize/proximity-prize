import ProximityPrize.Benchmark.BinaryTargetLower
import ProximityPrize.SubmissionBinaryLower.ProtocolComplete6410
set_option Elab.async false

namespace ProximityPrize.Benchmark.Binary

/-- The binary 64.12-bit certificate at radius 78,746,230 / 2^28. -/
theorem candidate : ProtocolClaim 6412 78746230 268435456 :=
  ProximityPrize.SubmissionBinaryLower.B6410ProtocolComplete.protocol_6410

end ProximityPrize.Benchmark.Binary

#print axioms ProximityPrize.Benchmark.Binary.candidate

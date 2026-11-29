import ProximityPrize.Benchmark.BinaryTargetLower
import ProximityPrize.SubmissionBinaryLower.BetaKernelProtocol6407
set_option Elab.async false

namespace ProximityPrize.Benchmark.Binary

/-- The binary 64.07-bit certificate at radius 78,694,863 / 2^28. -/
theorem candidate : ProtocolClaim 6407 78694863 268435456 :=
  ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly.native_protocol_6407

end ProximityPrize.Benchmark.Binary

#print axioms ProximityPrize.Benchmark.Binary.candidate

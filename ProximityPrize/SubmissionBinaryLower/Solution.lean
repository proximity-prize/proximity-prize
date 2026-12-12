import ProximityPrize.Benchmark.BinaryTargetLower
import ProximityPrize.SubmissionBinaryLower.ProtocolComplete6410
set_option Elab.async false

namespace ProximityPrize.Benchmark.Binary

/-- The binary 64.16-bit certificate at radius 78,787,314 / 2^28. -/
theorem candidate : ProtocolClaim 6416 78787314 268435456 :=
  ProximityPrize.SubmissionBinaryLower.B6410ProtocolComplete.protocol_6410

end ProximityPrize.Benchmark.Binary

#print axioms ProximityPrize.Benchmark.Binary.candidate

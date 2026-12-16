-- Based on the promoted 64.47 binary proof by gunjoh001 and its cited contributions.
import ProximityPrize.Benchmark.BinaryTargetLower
import ProximityPrize.SubmissionBinaryLower.GroupOfProtocolComplete6410
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthPrMain47
set_option Elab.async false

namespace ProximityPrize.Benchmark.Binary

/-- The binary 64.48-bit certificate at radius 79,115,665 / 2^28. -/
theorem candidate : ProtocolClaim 6448 79115665 268435456 :=
  ProximityPrize.SubmissionBinaryLower.B6410ProtocolComplete.protocol_with_closure47
    ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.Family47.close_main47

end ProximityPrize.Benchmark.Binary

#print axioms ProximityPrize.Benchmark.Binary.candidate

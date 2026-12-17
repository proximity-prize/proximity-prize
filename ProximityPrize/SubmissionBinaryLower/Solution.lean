-- Based on the promoted 64.46 binary proof by patternrecognition9-del and its cited contributions.
import ProximityPrize.Benchmark.BinaryTargetLower
import ProximityPrize.SubmissionBinaryLower.GroupOfProtocolComplete6410
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthPrMain47
set_option Elab.async false

namespace ProximityPrize.Benchmark.Binary

/-- The binary 64.50-bit certificate at radius 79,136,168 / 2^28. -/
theorem candidate : ProtocolClaim 6450 79136168 268435456 :=
  ProximityPrize.SubmissionBinaryLower.B6410ProtocolComplete.protocol_with_closure47
    ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.Family47.close_main47

end ProximityPrize.Benchmark.Binary

#print axioms ProximityPrize.Benchmark.Binary.candidate

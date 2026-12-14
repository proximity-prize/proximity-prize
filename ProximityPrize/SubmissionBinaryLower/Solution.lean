-- Adapted from public Yukon PRs 779 (patternrecognition9-del) and 781 (RKursatV).
import ProximityPrize.Benchmark.BinaryTargetLower
import ProximityPrize.SubmissionBinaryLower.GroupOfProtocolComplete6410
set_option Elab.async false

namespace ProximityPrize.Benchmark.Binary

/-- The binary 64.46-bit certificate at radius 79,095,159 / 2^28. -/
theorem candidate : ProtocolClaim 6446 79095159 268435456 :=
  ProximityPrize.SubmissionBinaryLower.B6410ProtocolComplete.protocol_6410

end ProximityPrize.Benchmark.Binary

#print axioms ProximityPrize.Benchmark.Binary.candidate

-- This revision builds on gunjoh001, Yukon submission f38476ae-f27d-451a-92bd-030ce624df71.
-- Adapted from public Yukon PRs 779 (patternrecognition9-del) and 781 (RKursatV).
import ProximityPrize.Benchmark.BinaryTargetLower
import ProximityPrize.SubmissionBinaryLower.ProtocolComplete6410
set_option Elab.async false

namespace ProximityPrize.Benchmark.Binary

/-- The binary 64.38-bit certificate at radius 79,013,116 / 2^28. -/
theorem candidate : ProtocolClaim 6439 79023487 268435456 :=
  ProximityPrize.SubmissionBinaryLower.B6410ProtocolComplete.protocol_6410

end ProximityPrize.Benchmark.Binary

#print axioms ProximityPrize.Benchmark.Binary.candidate

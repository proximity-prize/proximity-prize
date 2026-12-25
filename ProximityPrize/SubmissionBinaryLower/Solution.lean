-- This proof builds on the promoted binary 64.64 entry.
-- Based on the 64.62 proof by patternrecognition9-del and the 64.61 proof by jonashertner.
-- Extends eylonyogev’s 64.54 proof, RKursatV’s 64.52 tree, gunjoh001’s 64.46 proof
-- and the import ordering of patternrecognition9-del. See the submission note
-- and paired source citations for the rest of the proof history.
import ProximityPrize.Benchmark.BinaryTargetLower
import ProximityPrize.SubmissionBinaryLower.GroupOfProtocolComplete6410
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthPrMain47
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.Benchmark.Binary
/-- The binary 64.67-bit certificate at radius 79,310,354 / 2^28. -/
theorem candidate : ProtocolClaim 6467 79310354 268435456 :=
 ProximityPrize.SubmissionBinaryLower.B6410ProtocolComplete.protocol_with_closure47
  ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.Family47.close_main47
end ProximityPrize.Benchmark.Binary
#print axioms ProximityPrize.Benchmark.Binary.candidate

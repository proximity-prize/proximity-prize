-- Extends the 64.46 proof by gunjoh001 (Yukon da3d43e5), itself based on
-- the public work of patternrecognition9-del and RKursatV.
import ProximityPrize.Benchmark.BinaryTargetLower
import ProximityPrize.SubmissionBinaryLower.GroupOfProtocolComplete6410
set_option Elab.async false

namespace ProximityPrize.Benchmark.Binary
open ProximityPrize.SubmissionBinaryLower

/-- Greatest safe dyadic with denominator 2^40 below the next Hamming step. -/
theorem candidate : ProtocolClaim 6446 323973808127 1099511627776 :=
  B6410ProtocolComplete.interval _ _
    (by norm_num [B6410Radius.radius, B6410Radius.numerator, B6410Radius.denominator, claimedRadius, div_le_div_iff₀])
    (by norm_num [claimedRadius])

end ProximityPrize.Benchmark.Binary

#print axioms ProximityPrize.Benchmark.Binary.candidate

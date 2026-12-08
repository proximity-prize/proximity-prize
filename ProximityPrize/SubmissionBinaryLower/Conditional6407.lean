import ProximityPrize.SubmissionBinaryLower.HardReduction6407
import ProximityPrize.SubmissionBinaryLower.HardFactorResidual6407
import ProximityPrize.SubmissionBinaryLower.HardScalarResidual6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Conditional
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

/-- The 6408 protocol claim from the low-height low-gap original-label estimate
and the low-gap scalar-list estimate. -/
theorem protocol_of_remaining
    (labels : B6407HardFactorResidual.RemainingLabels)
    (band1b : B6407HardFactorResidual.Band1bLabels)
    (list : B6407HardScalarResidual.RemainingScalar)
    (band1bS : B6407HardScalarResidual.Band1bScalar) : ProtocolClaim 6408 78705137 268435456 :=
  B6407HardReduction.protocol (B6407HardFactorResidual.of_remaining labels band1b)
    (B6407HardScalarResidual.of_remaining list band1bS)

end ProximityPrize.SubmissionBinaryLower.B6407Conditional

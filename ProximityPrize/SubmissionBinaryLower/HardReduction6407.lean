import ProximityPrize.SubmissionBinaryLower.LinearSplit6407
import ProximityPrize.SubmissionBinaryLower.ScalarCases6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HardReduction
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

theorem protocol (line : B6407LinearSplit.HardLinear) (list : B6407ScalarCases.HardList) :
    ProtocolClaim 6408 78705151 268435456 :=
  B6407FactorAssembly.protocol_from_factor_and_scalar
    (B6407FactorCases.positive (B6407LinearSplit.linear_of_hard line) B6407QuadraticCase.quadratic)
    (B6407ScalarCases.scalar_of_hard list)

end ProximityPrize.SubmissionBinaryLower.B6407HardReduction

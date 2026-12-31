import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.GladeFinal
import ProximityPrize.SubmissionLower.Scalar7101
import ProximityPrize.SubmissionLower.SummitLegacy7114
import ProximityPrize.SubmissionLower.Join7115

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

namespace ProximityPrize.Benchmark
theorem candidate : ProtocolClaim 7116 417 1304 :=
  join7115 Koala7101.Protocol.scalar_list lower15full upper15full
end ProximityPrize.Benchmark

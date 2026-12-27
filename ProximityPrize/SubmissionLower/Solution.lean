import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Last7101
import ProximityPrize.SubmissionLower.AffineLower
import ProximityPrize.SubmissionLower.Sky112
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.Benchmark

theorem candidate : ProtocolClaim 7111 225 704 :=
  Koala7101.join_intervals Aster71.through979 Iris71.Geo.high7101

end ProximityPrize.Benchmark

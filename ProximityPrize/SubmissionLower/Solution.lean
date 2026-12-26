import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Last7101
import ProximityPrize.SubmissionLower.Grove7101
import ProximityPrize.SubmissionLower.Sky112
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.Benchmark

theorem candidate : ProtocolClaim 7110 704 2203 :=
  Koala7101.join_intervals Aster71.through963 Iris71.Geo.high7101

end ProximityPrize.Benchmark

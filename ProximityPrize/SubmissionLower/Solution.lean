import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Test963Chain
import ProximityPrize.SubmissionLower.Sky112

-- Sky from akki-rock05's 9ca49b40, extending Meganpark's 71.09 proof.
set_option autoImplicit false
namespace ProximityPrize.Benchmark

theorem candidate : ProtocolClaim 7110 704 2203 :=
  candidate_of_sky963 Iris71.Geo.high7101

end ProximityPrize.Benchmark

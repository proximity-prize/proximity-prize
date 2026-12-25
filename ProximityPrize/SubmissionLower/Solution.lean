import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Last7101

set_option autoImplicit false

namespace ProximityPrize.Benchmark

/-- A 71.02-bit KoalaBear IRS certificate at radius 280/877.
The scalar and slope estimates use 178450 agreements out of 262144.
The extractor error is at most 2^(-128). The query estimate uses
(597/877)^128 ≤ 2^(-71.02). The pole argument separates heights
1 through 879 from the geometric argument beginning at 880. -/
theorem candidate : ProtocolClaim 7102 280 877 :=
  Koala7101.claim

end ProximityPrize.Benchmark

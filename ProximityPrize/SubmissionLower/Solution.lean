import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Last7101

set_option autoImplicit false

namespace ProximityPrize.Benchmark

/-- A 71.04-bit KoalaBear IRS certificate at radius 175/548.
The scalar and slope estimates use 178431 agreements out of 262144.
The extractor error is at most 2^(-128). The query estimate uses
(373/548)^128 ≤ 2^(-71.04). The pole argument separates heights
1 through 925 from the geometric argument beginning at 926. -/
theorem candidate : ProtocolClaim 7104 175 548 :=
  Koala7101.claim

end ProximityPrize.Benchmark

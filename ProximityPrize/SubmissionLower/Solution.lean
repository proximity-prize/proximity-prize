import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Last7101

set_option autoImplicit false

namespace ProximityPrize.Benchmark

/-- A 71.05-bit KoalaBear IRS certificate at radius 206/645.
The scalar and slope estimates use 178421 agreements out of 262144.
The extractor error is at most 2^(-128). The query estimate uses
(439/645)^128 ≤ 2^(-71.05). The pole argument separates heights
1 through 934 from the geometric argument beginning at 935. -/
theorem candidate : ProtocolClaim 7105 206 645 :=
  Koala7101.claim

end ProximityPrize.Benchmark

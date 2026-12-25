import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Last7101

set_option autoImplicit false

namespace ProximityPrize.Benchmark

/-- A 71.03-bit KoalaBear IRS certificate at radius 129/404.
The scalar and slope estimates use 178440 agreements out of 262144.
The extractor error is at most 2^(-128). The query estimate uses
(275/404)^128 ≤ 2^(-71.03). The pole argument separates heights
1 through 873 from the geometric argument beginning at 874. -/
theorem candidate : ProtocolClaim 7103 129 404 :=
  Koala7101.claim

end ProximityPrize.Benchmark

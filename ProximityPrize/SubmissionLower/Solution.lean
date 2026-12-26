import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Last7101

set_option autoImplicit false

namespace ProximityPrize.Benchmark

/-- A 71.08-bit KoalaBear IRS certificate at radius 377/1180.
The agreement threshold is 178392 out of 262144 positions.
The query estimate uses (803/1180)^128 ≤ 2^(-71.08).
The scalar certificate uses degree 92 and index 36. The two chord
bounds apply through height 955 and from height 956 onward. -/
theorem candidate : ProtocolClaim 7108 377 1180 :=
  Koala7101.claim

end ProximityPrize.Benchmark

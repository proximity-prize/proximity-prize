import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Last7101

set_option autoImplicit false

namespace ProximityPrize.Benchmark

/-- A 71.07-bit KoalaBear IRS certificate at radius 468/1465.
The agreement threshold is 178402 out of 262144 positions.
The query estimate uses (997/1465)^128 ≤ 2^(-71.07).
The scalar certificate uses degree 89 and index 36. The two chord
bounds apply through height 930 and from height 931 onward. -/
theorem candidate : ProtocolClaim 7107 468 1465 :=
  Koala7101.claim

end ProximityPrize.Benchmark

import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Last7101

set_option autoImplicit false

namespace ProximityPrize.Benchmark

/-- A 71.06-bit KoalaBear IRS certificate at radius 176/551.
The agreement threshold is 178411 out of 262144 positions.
The query estimate uses (375/551)^128 ≤ 2^(-71.06).
The scalar certificate uses degree 89 and index 36. The two chord
bounds apply through height 935 and from height 936 onward. -/
theorem candidate : ProtocolClaim 7106 176 551 :=
  Koala7101.claim

end ProximityPrize.Benchmark

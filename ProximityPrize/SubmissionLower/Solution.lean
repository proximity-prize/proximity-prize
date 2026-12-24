import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Last7101

set_option autoImplicit false

namespace ProximityPrize.Benchmark

/-- A 71.01-bit certificate for the KoalaBear IRS reduction at radius 566/1773.

The 262144 sites require 178460 agreements. The extractor bound is 2^(-128).
The separate 128-query score uses (1207/1773)^128 ≤ 2^(-71.01).

`Koala7101.claim_of_last` combines the scalar and exceptional-slope bounds.
`Aster71.lastBands` completes its remaining interval using the multiplicity
certificates through excess 890 and the geometric estimate from 891.

This adapts eylonyogev's promoted 71.00 proof and earlier certificates.
The accompanying note gives the argument and provenance. -/
theorem candidate : ProtocolClaim 7101 566 1773 :=
  Koala7101.claim

end ProximityPrize.Benchmark

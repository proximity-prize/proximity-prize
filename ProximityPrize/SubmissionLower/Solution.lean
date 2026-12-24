-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Bridge71

set_option autoImplicit false
set_option maxRecDepth 24000

namespace ProximityPrize.Benchmark

/-- A 71.00-bit certificate for the KoalaBear IRS reduction at radius 143/448.

The 262144 sites require 178469 agreements. The certified extractor bound is
2^(-128). The score is the separate 128-query bound (305/448)^128 ≤ 2^(-71).

Proof guide

* `Koala71.Protocol.claim_of_list_and_marks` combines the scalar list bound
  88802302445381818 and the exceptional slope bound 186178425666013269.
* `Koala73.Slices.Orbit.mere_chord_large71` converts a violation of the second
  bound into a family of at least 186150617816332670 decoders.
* `Koala71.Slices.claim_given_high` uses `Aster71.positive` up to degree
  excess 880. The two higher ranges meet at 1080 and end at 5209.
* `Iris71.Geo.high_ranges` combines the two higher-range estimates.
  `Iris71.Geo.Radial.book880_valid` and `Iris71.Geo.Radial.book1080_valid`
  check the numerical certificates. `Quartz71.quarticPrice` and
  `Quartz71.tinyLinear` supply the specialized differential equation bounds.

This proof adapts earlier KoalaBear certificates, including the 70.19 and 70.59
sources and the surface and isolated-curve proofs of Jonas Hertner. The
accompanying submission note gives the mathematical argument and provenance. -/
theorem candidate : ProtocolClaim 7100 143 448 :=
  Iris71.Geo.claim_of_tiny Quartz71.tinyLinear

end ProximityPrize.Benchmark

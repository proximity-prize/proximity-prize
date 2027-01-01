import ProximityPrize.SubmissionLower.RadiusReduction
import ProximityPrize.SubmissionLower.LowClosure18
import ProximityPrize.SubmissionLower.HighClosure18
import ProximityPrize.SubmissionLower.LastMiddle18
import ProximityPrize.SubmissionLower.Verify684

/-!
The combinatorial estimates for 178295 agreements below are from
Harry0597, Yukon 29f54a7f-aa4e-4f85-87a3-f58227c236c4, PR 1020, with the faster
certificate checks from PR 1023 (2901d1c0-cea5-4736-acd7-4fb80f63ea12).
We combine the three estimates under one fixed cardinality and transfer the
result across an interval of radii, including its largest encodable member.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace ProximityPrize.Benchmark
open Aster71.Contact Aster71.Contact.Window18

theorem candidate : ProtocolClaim 7118 2950209599648539867 9223372036854702861 :=
  RadiusInterval.assemble Koala7101.Protocol.scalar_list nqz3
    (by
      intro r g t B V F a w c total agree low high
      exact Aster71.Contact.npy3 (nB3V localBounds18) c total agree low high)
    (by
      intro r g t B V F a w c total agree low peak high
      exact Atlas71.Physical.Mixed.Numeric.nC2L c total agree low peak high)

end ProximityPrize.Benchmark

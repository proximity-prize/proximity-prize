import ProximityPrize.SubmissionLower.Joined93
import ProximityPrize.SubmissionLower.Middle93Window

set_option autoImplicit false

namespace ProximityPrize.Benchmark

theorem candidate : ProtocolClaim 6993 151 479 :=
  Koala6993.Closing.joined93 Koala6993.MiddleWindow.middle

#print axioms candidate

end ProximityPrize.Benchmark

import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Test963Last7101
import ProximityPrize.SubmissionLower.Test963Grove7101

set_option autoImplicit false
theorem Aster71.through963_large {n : ℕ} (hn : 250650000000000000 ≤ n) :
    GoalPacket7101.ExcludeAt n 1 963 := by
  intro r g t B V F a w h ht hm lo hi
  exact GoalPacket7101.exclude_large Aster71.through963 (by decide) h
    (hn.trans ht.le) hm lo hi

namespace ProximityPrize.Benchmark

theorem candidate_of_sky963
    (sky : GoalPacket7101.ExcludeAt 250500000000000000 964 5411) : ProtocolClaim 7110 704 2203 :=
  Koala7101.join_intervals Aster71.through963 sky

end ProximityPrize.Benchmark

#print axioms Aster71.Swell.Trace.tilt
#print axioms Aster71.through963
#print axioms Koala7101.join_intervals
#print axioms ProximityPrize.Benchmark.candidate_of_sky963

import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.P16GladeFinal
import ProximityPrize.SubmissionLower.Scalar7101
import ProximityPrize.SubmissionLower.PeakLegacy7114
import ProximityPrize.SubmissionLower.CornerClose16
import ProximityPrize.SubmissionLower.Join7115

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

namespace ProximityPrize.Benchmark
open Atlas71.Physical.Mixed.Numeric

theorem upper7116 (corner : ¬ Corner7116) :
    GoalPacket7101.ExcludeAt 264940000000000000 1031 5516 := by
  have col : Reported72 := reported (group_allocated (classified_groups (shaped finalShape)))
  have closed : ¬ Peak7114 := no_peak (peak_report (peak_of_groups (groups_of_axes peakAxes)))
  intro r g t B V F a w c n u lo hi
  exact (reduce_peak col c n u lo (by omega) hi).elim closed corner

theorem candidate : ProtocolClaim 7116 417 1304 :=
  join7116 1030 Koala7101.Protocol.scalar_list lower7116 (upper7116 no_corner16)

end ProximityPrize.Benchmark

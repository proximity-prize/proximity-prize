import ProximityPrize.SubmissionLower.P16GladeFinal
import ProximityPrize.SubmissionLower.PeakLegacy7114
import ProximityPrize.SubmissionLower.CornerClose16

set_option Elab.async false
set_option linter.all false

namespace ProximityPrize.Benchmark
open Atlas71.Physical.Mixed.Numeric

theorem upper7117 (corner : ¬ Corner7116) :
    GoalPacket7101.ExcludeAt 264940000000000000 1070 5526 := by
  have col : Reported72 := reported (group_allocated (classified_groups (shaped finalShape)))
  have closed : ¬ Peak7114 := no_peak (peak_report (peak_of_groups (groups_of_axes peakAxes)))
  intro r g t B V F a w c n u lo hi
  exact (reduce_peak col c n u lo (by omega) hi).elim closed corner

theorem candidate : ProtocolClaim 7117 363 1135 :=
  Koala7101.join_at 1069 Koala7101.Protocol.scalar_list lower7117 (upper7117 no_corner16)

end ProximityPrize.Benchmark

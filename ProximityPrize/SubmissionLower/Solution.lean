import ProximityPrize.SubmissionLower.P16GladeFinal
import ProximityPrize.SubmissionLower.PeakLegacy7114
import ProximityPrize.SubmissionLower.CornerClose16
import ProximityPrize.SubmissionLower.Last7101
import ProximityPrize.SubmissionLower.Scalar7101
import ProximityPrize.SubmissionLower.RidgeEnd7117

set_option autoImplicit false
set_option linter.all false
namespace ProximityPrize.Benchmark
open Atlas71.Physical.Mixed.Numeric

theorem join7117 (low : GoalPacket7101.ExcludeAt 264940000000000000 1 1031)
    (col : Reported72) (peak : ¬ Peak7114) (corner : ¬ Corner7116)
    (top : ¬ RidgeTop7117) : ProtocolClaim 7117 363 1135 := by
  apply Koala7101.join_at 1031 Koala7101.Protocol.scalar_list low
  intro r g t B V F a w c n u lo hi
  by_cases lifted : 1043 ≤ B.natDegree+a
  · let h := max 1043 (B.natDegree-a)
    have hn : 1043 ≤ h := le_max_left ..
    have hu : h ≤ 5526 := by unfold h; omega
    exact (reduce_peak col c n u hn hu (by unfold h; omega)).elim peak corner
  exact no_ridge7117 col peak top (reduce_ridge col c n u rfl (by omega) (by omega) (by omega) (by omega) (by omega))
end ProximityPrize.Benchmark

namespace ProximityPrize.Benchmark
open Atlas71.Physical.Mixed.Numeric

theorem candidate : ProtocolClaim 7117 363 1135 :=
  join7117 lower7117 (reported (group_allocated (classified_groups (shaped finalShape))))
    (no_peak (peak_report (peak_of_groups (groups_of_axes peakAxes)))) no_corner16 no_top7117

end ProximityPrize.Benchmark

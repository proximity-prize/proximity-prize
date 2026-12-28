import ProximityPrize.SubmissionLower.RowNodes
import ProximityPrize.SubmissionLower.RowBounds
import ProximityPrize.SubmissionLower.GapRoll
import ProximityPrize.SubmissionLower.Slateord5_16
import ProximityPrize.SubmissionLower.Bentmix6_9P1
import ProximityPrize.SubmissionLower.Bentmix6_9P2
import ProximityPrize.SubmissionLower.Bentmix6_9A
import ProximityPrize.SubmissionLower.Bentmix6_9B
import ProximityPrize.SubmissionLower.Bentmix6_9C
import ProximityPrize.SubmissionLower.Bentmix6_9D
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
local notation "bk0" => GapPairSpan.ofCoverage
local notation "bk1" => GapPairSpan.join
local notation "bk2" => Coverage.join
local notation "bk3" => Coverage.stack
local notation "bk4" => Aster71.Swell.unpackNodes
local notation "bk5" => SlopeTrim.pairedRank
local notation "bk6" => rowSeries_chunk
theorem plan_pairlin6_11_31 : GapPairPlan 11 31:=by
  intro r hr g hg
  rcases hr with rfl|rfl
  · interval_cases g
    · exact b9_31_b0
    · exact b9_31_b1
    · exact b9_31_b2
    · exact b9_31_b3
    · exact b9_31_b4
    · exact b9_31_b5
    · exact b9_31_b6
  · interval_cases g
    · exact b9_31_b7
    · exact b9_31_b8
    · exact b9_31_b9
    · exact b9_31_b10
    · exact b9_31_b11
    · exact b9_31_b12
    · exact b9_31_b13
theorem plan_pairlin6_11_30 : GapPairPlan 11 30:=by
  intro r hr g hg
  rcases hr with rfl|rfl
  · interval_cases g
    · exact b9_30_b0
    · exact b9_30_b1
    · exact b9_30_b2
    · exact b9_30_b3
    · exact b9_30_b4
    · exact b9_30_b5
    · exact b9_30_b6
  · interval_cases g
    · exact b9_30_b7
    · exact b9_30_b8
    · exact b9_30_b9
    · exact b9_30_b10
    · exact b9_30_b11
    · exact b9_30_b12
    · exact b9_30_b13

end Aster71.Bevel

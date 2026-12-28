import ProximityPrize.SubmissionLower.RowNodes
import ProximityPrize.SubmissionLower.RowBounds
import ProximityPrize.SubmissionLower.GapRoll
import ProximityPrize.SubmissionLower.Slateord5_16
import ProximityPrize.SubmissionLower.Bentmix6_11P1
import ProximityPrize.SubmissionLower.Bentmix6_11A
import ProximityPrize.SubmissionLower.Bentmix6_11B
import ProximityPrize.SubmissionLower.Bentmix6_11C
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
theorem plan_pairlin6_10_31 : GapPairPlan 10 31:=by
  intro r hr g hg
  rcases hr with rfl|rfl
  · interval_cases g
    · exact b11_31_b0
    · exact b11_31_b1
    · exact b11_31_b2
    · exact b11_31_b3
    · exact b11_31_b4
    · exact b11_31_b5
    · exact b11_31_b6
  · interval_cases g
    · exact b11_31_b7
    · exact b11_31_b8
    · exact b11_31_b9
    · exact b11_31_b10
    · exact b11_31_b11
    · exact b11_31_b12
    · exact b11_31_b13
end Aster71.Bevel

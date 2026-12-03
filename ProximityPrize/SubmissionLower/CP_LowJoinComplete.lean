import ProximityPrize.SubmissionLower.CP_LowJoinTileData01
import ProximityPrize.SubmissionLower.CP_LowJoinTileData03
import ProximityPrize.SubmissionLower.CP_LowJoinTileData06
import ProximityPrize.SubmissionLower.CP_LowJoinTileData09
import ProximityPrize.SubmissionLower.CP_LowJoinTileData11
import ProximityPrize.SubmissionLower.CP_LowJoinTileData17
import ProximityPrize.SubmissionLower.CP_LowJoinTileData29
import ProximityPrize.SubmissionLower.CP_LowJoinEndpointCore
import ProximityPrize.SubmissionLower.CP_LowJoinFamily

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.LowJoin
open LowJoinTileTable

private theorem point_table :
    LowJoinAllocation.PointTable LowJoinCompanion.order LowJoinCompanion.book
      LowJoinGateQuote.G LowJoinGateQuote.Gated := by
  intro k r hr x valid strong fit
  fin_cases k
  · exact LowJoinTileData00.point hr x valid strong fit
  · exact LowJoinTileData01.point hr x valid strong fit
  · exact LowJoinTileData02.point hr x valid strong fit
  · exact LowJoinTileData03.point hr x valid strong fit
  · exact LowJoinTileData04.point hr x valid strong fit
  · exact LowJoinTileData05.point hr x valid strong fit
  · exact LowJoinTileData06.point hr x valid strong fit
  · exact LowJoinTileData07.point hr x valid strong fit
  · exact LowJoinTileData08.point hr x valid strong fit
  · exact LowJoinTileData09.point hr x valid strong fit
  · exact LowJoinTileData10.point hr x valid strong fit
  · exact LowJoinTileData11.point hr x valid strong fit
  · exact LowJoinTileData12.point hr x valid strong fit
  · exact LowJoinTileData13.point hr x valid strong fit
  · exact LowJoinTileData14.point hr x valid strong fit
  · exact LowJoinTileData15.point hr x valid strong fit
  · exact LowJoinTileData16.point hr x valid strong fit
  · exact LowJoinTileData17.point hr x valid strong fit
  · exact LowJoinTileData18.point hr x valid strong fit
  · exact LowJoinTileData19.point hr x valid strong fit
  · exact LowJoinTileData20.point hr x valid strong fit
  · exact LowJoinTileData21.point hr x valid strong fit
  · exact LowJoinTileData22.point hr x valid strong fit
  · exact LowJoinTileData23.point hr x valid strong fit
  · exact LowJoinTileData24.point hr x valid strong fit
  · exact LowJoinTileData25.point hr x valid strong fit
  · exact LowJoinTileData26.point hr x valid strong fit
  · exact LowJoinTileData27.point hr x valid strong fit
  · exact LowJoinTileData28.point hr x valid strong fit
  · exact LowJoinTileData29.point hr x valid strong fit
  · exact LowJoinTileData30.point hr x valid strong fit
  · exact LowJoinTileData31.point hr x valid strong fit
  · exact LowJoinTileData32.point hr x valid strong fit
  · exact LowJoinTileData33.point hr x valid strong fit
  · exact LowJoinTileData34.point hr x valid strong fit
  · exact LowJoinTileData35.point hr x valid strong fit
  · exact LowJoinTileData36.point hr x valid strong fit
  · exact LowJoinTileData37.point hr x valid strong fit
  · exact LowJoinTileData38.point hr x valid strong fit
  · exact LowJoinTileData39.point hr x valid strong fit
  · exact LowJoinTileData40.point hr x valid strong fit
  · exact LowJoinTileData41.point hr x valid strong fit

theorem family_count {cap u del Γ} (M : P1.ModelAt cap u del)
    (F : P1.FamilyAt 179720 M Γ) (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2294) :
    Γ.card ≤ 274779277239088019 :=
  family_with_points point_table M F lo hi

#print axioms family_count
end Checkpoint.LowJoin

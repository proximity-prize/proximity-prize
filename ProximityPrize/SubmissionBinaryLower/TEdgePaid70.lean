import ProximityPrize.SubmissionBinaryLower.TEdgePart0x70
import ProximityPrize.SubmissionBinaryLower.TEdgePart1x70
import ProximityPrize.SubmissionBinaryLower.TEdgePart2x70
import ProximityPrize.SubmissionBinaryLower.TEdgePart3x70
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430

theorem edgePaid70 {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (rg:EdgeRange70 H y m):EdgeBill70 x db dp fund:=by
 rcases rg with row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row
 ·exact edgeAccount0x70 ac row
 ·exact edgeAccount1x70 ac row
 ·exact edgeAccount2x70 ac row
 ·exact edgeAccount3x70 ac row
 ·exact edgeAccount4x70 ac row
 ·exact edgeAccount5x70 ac row
 ·exact edgeAccount6x70 ac row
 ·exact edgeAccount7x70 ac row
 ·exact edgeAccount8x70 ac row
 ·exact edgeAccount9x70 ac row
 ·exact edgeAccount10x70 ac row
 ·exact edgeAccount11x70 ac row
 ·exact edgeAccount12x70 ac row
 ·exact edgeAccount13x70 ac row
 ·exact edgeAccount14x70 ac row
 ·exact edgeAccount15x70 ac row
end ProximityPrize.SubmissionBinaryLower.T60

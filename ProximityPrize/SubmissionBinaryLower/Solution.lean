-- Reduction argument based on Meganpark980320's public 64.71 certificate
-- 61cb9102-8367-440c-93ac-f6d63f113adb (d25b8cc), extending 5a127fe.
-- The radius is the greatest admissible fraction below the next Hamming
-- threshold under the 63-bit component limit. See B6410Radius.maximal_radius.
import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.RatioPrice69
import ProximityPrize.SubmissionBinaryLower.RatioFit69
import ProximityPrize.SubmissionBinaryLower.LLPrice69
import ProximityPrize.SubmissionBinaryLower.LLFit69
-- This certificate uses the promoted 64.67 proof by patternrecognition9-del
-- and the earlier binary lower certificates credited in the submission note.
import ProximityPrize.SubmissionBinaryLower.FirstCharge69
import ProximityPrize.Benchmark.BinaryTargetLower
import ProximityPrize.SubmissionBinaryLower.GroupOfProtocolComplete6410
import ProximityPrize.SubmissionBinaryLower.ScalarTickets65

set_option Elab.async false
namespace ProximityPrize.Benchmark.Binary
/-- The binary 64.71-bit certificate at radius 2726494167767998162 / 9223372036853971125. -/
theorem candidate : ProtocolClaim 6471 2726494167767998162 9223372036853971125 := by
 letI : ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430.ExpenseProof69 := ⟨@ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430.expense_cut⟩
 letI : ProximityPrize.SubmissionBinaryLower.T60.MoveProof69 := by
  constructor
  ·intro x z base gate cash pay
   rcases pay with h|h|h
   ·exact ProximityPrize.SubmissionBinaryLower.T60.LLFit69 base gate h
   ·exact ProximityPrize.SubmissionBinaryLower.T60.RatioFit69 base gate h
   exact ProximityPrize.SubmissionBinaryLower.T60.edgeFit70 base gate h
  ·intro x z ee db dt du ix sl back gate fit mv bound cash pay paid
   rcases pay with h|h|h
   ·exact ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430.Price60.to71 (ProximityPrize.SubmissionBinaryLower.T60.LLPrice69 gate fit mv bound h paid)
   ·exact ProximityPrize.SubmissionBinaryLower.T60.RatioPrice69 gate fit mv bound h
   exact ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430.Price60.to71 (ProximityPrize.SubmissionBinaryLower.T60.edgePrice70 gate fit mv bound h)
 exact ProximityPrize.SubmissionBinaryLower.B6410ProtocolComplete.protocol_with_closure47
   ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.Family47.close_main47
end ProximityPrize.Benchmark.Binary
#print axioms ProximityPrize.Benchmark.Binary.candidate

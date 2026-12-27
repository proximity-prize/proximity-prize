import ProximityPrize.SubmissionBinaryLower.RatioFit69
import ProximityPrize.SubmissionBinaryLower.RatioPrice69



-- This certificate uses the promoted 64.67 proof by patternrecognition9-del
-- and the earlier binary lower certificates credited in the submission note.

import ProximityPrize.Benchmark.BinaryTargetLower
import ProximityPrize.SubmissionBinaryLower.GroupOfProtocolComplete6410
import ProximityPrize.SubmissionBinaryLower.ScalarTickets65
-- Base 64.73 proof from Meganpark980320 (ebce8e3d/6cccd0c9); certificate form after dadon's public ticket f742c3a6.
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.Benchmark.Binary
/-- The binary 64.73-bit certificate at radius 79,371,903 / 2^28. -/
theorem candidate : ProtocolClaim 6473 79371903 268435456 := by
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
   ·exact ProximityPrize.SubmissionBinaryLower.T60.LLPrice69 gate fit mv bound h paid
   ·exact ProximityPrize.SubmissionBinaryLower.T60.RatioPrice69 gate fit mv bound h
   exact ProximityPrize.SubmissionBinaryLower.T60.edgePrice70 gate fit mv bound h paid
 exact ProximityPrize.SubmissionBinaryLower.B6410ProtocolComplete.protocol_with_closure47
   ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.Family47.close_main47
end ProximityPrize.Benchmark.Binary
#print axioms ProximityPrize.Benchmark.Binary.candidate

import ProximityPrize.SubmissionBinaryLower.RatioFit69
import ProximityPrize.SubmissionBinaryLower.RatioPrice69
import ProximityPrize.Benchmark.BinaryTargetLower
import ProximityPrize.SubmissionBinaryLower.GroupOfProtocolComplete6410
import ProximityPrize.SubmissionBinaryLower.ScalarTickets65
set_option Elab.async false
set_option linter.all false
-- This certificate uses the promoted 64.67 proof by patternrecognition9-del
-- and the earlier binary lower certificates credited in the submission note.

namespace ProximityPrize.Benchmark.Binary
/-- The binary 64.74-bit certificate at radius 79,382,143 / 2^28. -/
theorem candidate : ProtocolClaim 6474 79382143 268435456 := by
 letI : ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69 := ⟨@ProximityPrize.SubmissionBinaryLower.ucl.uCBz⟩
 letI : ProximityPrize.SubmissionBinaryLower.T60.MoveProof69 := by
  constructor
  ·intro x z base gate cash pay
   rcases pay with h|h|h
   ·exact ProximityPrize.SubmissionBinaryLower.T60.uBSD base gate h
   ·exact ProximityPrize.SubmissionBinaryLower.T60.uBSb base gate h
   exact ProximityPrize.SubmissionBinaryLower.T60.uB8z base gate h
  ·intro x z ee db dt du ix sl back gate fit mv bound cash pay paid
   rcases pay with h|h|h
   ·exact ProximityPrize.SubmissionBinaryLower.T60.uBSH gate fit mv bound h paid
   ·exact ProximityPrize.SubmissionBinaryLower.T60.uBSc gate fit mv bound h
   exact ProximityPrize.SubmissionBinaryLower.T60.uB9J gate fit mv bound h paid
 exact ProximityPrize.SubmissionBinaryLower.uBQ2.uDAa
   ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.uBd1
end ProximityPrize.Benchmark.Binary
#print axioms ProximityPrize.Benchmark.Binary.candidate

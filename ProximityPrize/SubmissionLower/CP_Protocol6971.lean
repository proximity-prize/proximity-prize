import ProximityPrize.SubmissionLower.CP_HeadJoin
import ProximityPrize.SubmissionLower.CP_EarlyJoinPair
import ProximityPrize.SubmissionLower.CP_EarlyJoinCombined
import ProximityPrize.SubmissionLower.CP_LowJoinComplete

set_option Elab.async false
set_option autoImplicit false

theorem Checkpoint.protocol6971 :
    ProximityPrize.Benchmark.ProtocolClaim 6971 337612799 1073741824 := by
  apply Checkpoint.HeadJoin.protocol
  · intro u del M Γ F lo hi
    exact Checkpoint.LowJoin.family_count M F lo hi
  · intro u del M Γ F lo hi
    by_cases neck : M.overhead≤2333
    · exact Checkpoint.NeckJoin.count M F lo neck
    · exact Checkpoint.EarlyJoinCombined.count M F (by omega) hi

#print axioms Checkpoint.protocol6971

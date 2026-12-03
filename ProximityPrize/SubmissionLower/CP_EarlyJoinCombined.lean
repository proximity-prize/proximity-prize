import ProximityPrize.SubmissionLower.CP_EarlyJoin
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridge

set_option Elab.async false
set_option autoImplicit false

namespace Checkpoint.EarlyJoinCombined

open K1 (I K)

/-- The two native early routers cover every height in the combined interval. -/
theorem count {u : P1.Words} {deleted : Finset I} (M : P1.ModelAt 33775 u deleted)
    {Γ : Finset K} (F : P1.FamilyAt 179720 M Γ)
    (lo : 2334≤M.overhead) (hi : M.overhead≤2432) : Γ.card≤274779277239088019 := by
  by_cases early : M.overhead≤2411
  · exact EarlyJoin.count M F lo early
  · exact EarlyJoinBridge.count M F (by omega) hi

#print axioms count

end Checkpoint.EarlyJoinCombined

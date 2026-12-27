import ProximityPrize.SubmissionBinaryLower.StableGuard72
import ProximityPrize.SubmissionBinaryLower.EighthGuardExtra72
import ProximityPrize.SubmissionBinaryLower.OrderBills69
import ProximityPrize.SubmissionBinaryLower.CapsBilling65
set_option linter.all false

section UnitExpenseGoal69
section
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
open T60
/-- The cost implication used by both terminal reductions. Its proof is supplied
when the two independent parts of the certificate are combined. -/
class ExpenseProof69 : Prop where
 settle {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1302*(2*x 4+x 5)≤315373000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤318477000+1145*x 6)
  (extra65:StableGuard72 x z)
  (e8gate:eighthGuardExtra72 x z)
  (log:Bill x z):terminalPrices x z
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end
end UnitExpenseGoal69

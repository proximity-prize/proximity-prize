import ProximityPrize.SubmissionLower.Admission18
import ProximityPrize.SubmissionLower.LedgerWide18T3
import ProximityPrize.SubmissionLower.LedgerWide18T8
import ProximityPrize.SubmissionLower.LedgerWide18T15
import ProximityPrize.SubmissionLower.LedgerWide18T4
import ProximityPrize.SubmissionLower.LedgerWide18T9
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers
theorem walletPaid:account.Paid:=
 Wallet.real (x:=wallet) ledger3 ledger4 ledger8 ledger9 npy9
def LocalBounds:Prop:= ∀b u,nav4 b u→Bound18 b u (feeRule.costs.cut b u)
theorem nB3V(h:LocalBounds):Complete:=
 folded (liveRecord h) (MenuPlan.breakdown walletPaid)
end Aster71.Contact.Window18
end

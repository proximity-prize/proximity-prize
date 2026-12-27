import ProximityPrize.SubmissionBinaryLower.StableGuard72
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.Bypass69
import ProximityPrize.SubmissionBinaryLower.Price71

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R BetaKernel.Table

theorem MoveBare69.withCorrection {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (m:MoveBare69 x z ee db dt du ix sl back) (cor:wall1Correction x) {raw:ℚ} (hr:0≤raw) :
 Move48 x z ee db dt du ix sl raw :=
 ⟨⟨m.core.row,m.core.hz,m.core.short39,m.core.tight42,cor,m.core.op1,m.core.op2,m.core.op3⟩,
  m.tail,m.roof,m.dn,m.tn,m.un,m.sn,m.si,m.ht,m.ha,m.hb,m.hm,hr⟩

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table

/-- The two exceptional rows supply a stationary bound at the unit polynomials,
and price each actual move with its own cut and pole degrees. -/
class MoveProof69 : Prop where
 fit {x:ℕ→ℚ} {z:ℚ} (base:BareCore69 x z) (gate:StableGuard72 x z)
   {cash:ℚ} (pay:MoveBill69 x z 0 0 0 cash) : FitsBare69 x z
 price {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
   (gate:StableGuard72 x z) (fit:FitsBare69 x z)
   (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
   {cash:ℚ} (pay:MoveBill69 x z db (2*dt+du) dt cash) (paid:cash≤back) :
   Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back

end ProximityPrize.SubmissionBinaryLower.T60

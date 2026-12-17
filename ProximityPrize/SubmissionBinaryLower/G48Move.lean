import ProximityPrize.SubmissionBinaryLower.EvenBridge47
import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.G48Core
import ProximityPrize.SubmissionBinaryLower.FourthRoofCuts48

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R BetaKernel.Table
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 6300

structure Move48 (x:ℕ→ℚ) (z ee db dt du ix sl back:ℚ) : Prop where
  core:Core48 x z
  tail:Core48.tail x z ee
  roof:RoofRows48 x ix
  dn:0≤ db
  tn:0≤ dt
  un:0≤ du
  sn:0≤ sl
  si:sl ≤ ix
  ht:z+4*dt ≤ x 8
  ha:x 8+4*ix+sl≤ x 1
  hb:x 9+2*ix+sl+2≤ x 1
  hm:x 10+4*ix+sl+5≤2*x 1
  bn:0≤ back
  ar:(wall1RowI x ∧ lossE x ∧ GrowsMove49 db (2*dt+du) back (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
      (x 4 + x 5) (x 5) (x 6)) ∨
    (wall1RowIII x ∧ lossEven72 x ∧ EvenRows49 x z db (2*dt+du) ∧ EvenExtra50 x z db (2*dt+du) back)

def Move48.limit (x:ℕ→ℚ) (dt j gain o d:ℚ) : Prop :=
  100000000*x 1+92870000*x 4+130230000*x 5+212460000*j+139000000*dt+84298*gain ≤
    30172200000000+120220000*x 6+5050000000*o+415600000*d

def Move48.unpaid (x:ℕ→ℚ) (db dt du ix back j:ℚ):Prop:=
    17766125*back+5160000000000≤
    325223020740072-1085524375*x 1-3997480318*x 4-1214000000*x 5+
    1302626789*x 6+7000000*(x 4+x 5+x 6)+8451200000*320+
    8223387500*db+9665000000*dt+8578710000*ix+1086000000*du+
    8451200000*x 4+5668200000*j+17766125*(du+9*dt)

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

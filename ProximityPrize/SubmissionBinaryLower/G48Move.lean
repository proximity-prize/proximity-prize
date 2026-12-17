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

def Move48.tail51 (x:ℕ→ℚ) (z ee:ℚ):=0≤ee ∧
  1000000*x 1+2417031*x 4+1208394*x 5-1109437*x 6-74473*z+29000*ee < 280550000000

structure Move48 (x:ℕ→ℚ) (z ee db dt du ix sl back:ℚ) : Prop where
  core:Core48 x z
  tail:Move48.tail51 x z ee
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
  ar:(wall1RowI x ∧ lossE x ∧ GrowsMove49 db (2*dt+du) back dt (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
      (x 4 + x 5) (x 5) (x 6)) ∨
    (wall1RowIII x ∧ lossEven72 x ∧ EvenRows49 x z db (2*dt+du) ∧ EvenExtra50 x z db (2*dt+du) back)

def Move48.needs52 (x:ℕ→ℚ) (db dt du ix back:ℚ) : Prop :=
  17766125*back+5100000000000 ≤
    325223020740072-1085524375*x 1-3997480318*x 4-1330000000*x 5+
    1302626789*x 6+7000000*(x 4+x 5+x 6)+8451200000*(400+x 4)+
    8223387500*db+9665000000*dt+8578710000*ix+1086000000*du+5668200000*dt+17766125*(du+9*dt)

def Move48.limit51 (x:ℕ→ℚ) (dt j gain o d ix:ℚ) : Prop :=
  100000000*x 1+136891850*x 4+130236400*x 5+242815300*j+150279610*dt+165600000*ix+84298*gain ≤
    30293500000000+120076010*x 6+2783000000*o+415500000*d

def Move48.limitCold51 (x:ℕ→ℚ) (dt j gain o d ix:ℚ) : Prop :=
  100000000*x 1+136891850*x 4+130236400*x 5+214015300*j+139079610*dt+149000000*ix+84298*gain ≤
    30293500000000+120076010*x 6+2783000000*o+415500000*d

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

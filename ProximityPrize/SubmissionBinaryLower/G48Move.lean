import ProximityPrize.SubmissionBinaryLower.G48Core
import ProximityPrize.SubmissionBinaryLower.FourthRoofCuts48

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R BetaKernel.Table
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 6300

structure Move48 (x:ℕ→ℚ) (z ee db dt du ix sl:ℚ) : Prop where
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
  ar:GrowsMove48 db (2*dt+du) (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
      (x 4 + x 5) (x 5) (x 6)

def Move48.limit (x:ℕ→ℚ) (dt j gain o d:ℚ) : Prop :=
  100000000*x 1+193080000*x 4+130230000*x 5+212460000*j+124180000*dt+84298*gain ≤
    30048330000000+120220000*x 6+5029000000*o+415600000*d

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

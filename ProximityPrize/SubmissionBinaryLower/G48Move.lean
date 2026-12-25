import ProximityPrize.SubmissionBinaryLower.FourthRoofNative48
set_option linter.all false



set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
def Move48.tail51 (x:ℕ→ℚ) (z ee:ℚ):=0≤ee ∧
 1000000*x 1+2416768*x 4+1208279*x 5-1107703*x 6-74453*z+33295*ee<288668000000
structure Move48 (x:ℕ→ℚ) (z ee db dt du ix sl back:ℚ):Prop where
 core:Core48 x z
 tail:Move48.tail51 x z ee
 roof:RoofRows48 x ix
 dn:0≤ db
 tn:0≤ dt
 un:0≤ du
 sn:0≤ sl
 si:sl ≤ ix
 ht:z+4*dt≤x 8
 ha:x 8+4*ix+sl≤ x 1
 hb:x 9+2*ix+sl+2≤ x 1
 hm:x 10+4*ix+sl+5≤2*x 1
 bn:0≤ back
 ar:(wall1RowI x∧lossE x∧GrowsMove49 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19)
   (x 4+x 5) (x 5) (x 6)) ∨
  (wall1RowIII x∧lossEven72 x∧EvenRows49 x z db (2*dt+du)∧EvenExtra50 x z db (2*dt+du) back)
def Move48.limit51 (x:ℕ→ℚ) (dt j gain o d ix:ℚ):Prop :=
 100000000*x 1+136862000*x 4+130236400*x 5+242650000*j+150274000*dt+165600000*ix+84298*gain ≤
  30417500000000+120076100*x 6+3051000000*o+415500000*d
def Move48.limitCold51 (x:ℕ→ℚ) (dt j gain o d ix:ℚ):Prop :=
 100000000*x 1+136862000*x 4+130236400*x 5+213850000*j+139074000*dt+149000000*ix+84298*gain ≤
  30417500000000+120076100*x 6+3051000000*o+415500000*d

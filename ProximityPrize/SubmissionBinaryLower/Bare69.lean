import ProximityPrize.SubmissionBinaryLower.Fits72
import ProximityPrize.SubmissionBinaryLower.EarlyMove69

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R BetaKernel.Table

structure BareCore69 (x:ℕ→ℚ) (z:ℚ):Prop where
 row:DegreeRows x
 hz:z≤x 8
 short39:1000*x 1+1302*(2*x 4+x 5)≤315373000+1197*x 6
 tight42:1000*x 1+1317*(x 4+x 5)≤318477000+1145*x 6
 op1:evenObjective47 x z<(290227268289/1000000)
 op2:leadingObjective x z<(297835248260/1000000)
 op3:directObjective x z<(295515923869/1000000)

structure FitsBare69 (x:ℕ→ℚ) (z:ℚ):Prop where
 low:x 4+x 5≤19000
 high:x 6≤19800
 den:198100≤z
 area:x 4+x 5+x 6≤23300
 size:4*x 1+5*(x 4+x 5)≤1048577+z
 gap:x 1+(x 4+x 5)≤104100+z
 width:2*x 1+4*(x 4+x 5)<3*z+18000
 range:x 1+3*(x 4+x 5)≤343800
 spread:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4350000+8*x 6
 volume:2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5≤163308
 variation:2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<4*x 6+max 0 (max (x 6) (x 23))
 close67:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4194303+8*x 6 ∨
  8*(x 1+x 4+x 5)+6*(x 8-z)+6*(x 4+x 5)+6*x 14+8*(x 15-2*x 19)≤3145727+6*x 6

structure MoveBare69 (x:ℕ→ℚ) (z ee db dt du ix sl back:ℚ):Prop where
 core:BareCore69 x z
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
 floor71:du+9*dt≤back

theorem Fits60.toBare69 {x:ℕ→ℚ} {z:ℚ} (h:Fits60 x z) : FitsBare69 x z :=
 ⟨h.low,h.high,by linarith only [h.den],h.area,h.size,by linarith only [h.gap],by linarith only [h.width],h.range,by linarith only [h.spread],
  h.volume.trans (by norm_num),(h.variation.trans_le (add_le_add (le_refl _) (by
    linarith only[le_max_left (0:ℚ) (max (x 6) (x 23)),le_max_right (0:ℚ) (max (x 6) (x 23)),le_max_left (x 6) (x 23)]))),h.close67⟩

theorem Fits72.toBare69 {x:ℕ→ℚ} {z:ℚ} (h:Fits72 x z) : FitsBare69 x z :=
 ⟨h.low,h.high,h.den,h.area,h.size,h.gap,h.width,h.range,h.spread,
  h.volume.trans (by norm_num),(h.variation.trans_le (add_le_add (le_refl _) (by
    linarith only[le_max_left (0:ℚ) (max (x 6) (x 23)),le_max_right (0:ℚ) (max (x 6) (x 23)),le_max_left (x 6) (x 23)]))),h.close67⟩

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

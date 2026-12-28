import ProximityPrize.SubmissionBinaryLower.EarlyMove69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube BetaKernel.Table

structure BareCore69 (x:ℕ→ℚ) (z:ℚ):Prop where
 row:DegreeRows x
 hz:z≤x 8
 short39:1000*x 1+1300*(2*x 4+x 5)≤317102000+1197*x 6
 tight42:1000*x 1+1317*(x 4+x 5)≤320561000+1145*x 6
 op1:uhL x z<292045
 op2:leadingObjective x z<299931
 op3:directObjective x z<297500

structure FitsBare69 (x:ℕ→ℚ) (z:ℚ):Prop where
 low:x 4+x 5≤19610
 high:x 6≤21300
 den:195350≤z
 area:x 4+x 5+x 6≤24100
 size:4*x 1+5*(x 4+x 5)≤1048577+z
 gap:x 1+(x 4+x 5)≤106850+z
 width:2*x 1+4*(x 4+x 5)<3*z+32500
 range:x 1+3*(x 4+x 5)≤346100
 spread:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4380000+8*x 6
 volume:2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5≤174500
 variation:2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<6*x 6+max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))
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

theorem Fits60.uBPO {x:ℕ→ℚ} {z:ℚ} (h:Fits60 x z) (h6:0≤x 6) : FitsBare69 x z :=
 ⟨h.low,h.high,h.den,h.area,h.size,h.gap,h.width,h.range,h.spread,
  h.volume.trans (by norm_num),lt_of_lt_of_le h.variation (by linarith only [h6]),h.close67⟩

end ProximityPrize.SubmissionBinaryLower.ucl

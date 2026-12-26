import ProximityPrize.SubmissionBinaryLower.EarlyMove69

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R BetaKernel.Table

structure BareCore69 (x:ℕ→ℚ) (z:ℚ):Prop where
 row:DegreeRows x
 hz:z≤x 8
 short39:1000*x 1+1304*(2*x 4+x 5)≤314182000+1197*x 6
 tight42:1000*x 1+1317*(x 4+x 5)≤317032000+1145*x 6
 op1:evenObjective47 x z<289004
 op2:leadingObjective x z<296403
 op3:directObjective x z<294182

structure FitsBare69 (x:ℕ→ℚ) (z:ℚ):Prop where
 low:x 4+x 5≤19000
 high:x 6≤19000
 den:205200≤z
 area:x 4+x 5+x 6≤22832
 size:4*x 1+5*(x 4+x 5)≤1048577+z
 gap:x 1+(x 4+x 5)≤96800+z
 width:2*x 1+4*(x 4+x 5)<3*z+2400
 range:x 1+3*(x 4+x 5)≤342400
 spread:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4304000+8*x 6
 volume:2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5≤154000
 variation:2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<4*x 6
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

theorem Fits60.toBare69 {x:ℕ→ℚ} {z:ℚ} (h:Fits60 x z) : FitsBare69 x z :=
 ⟨h.low,h.high,h.den,h.area,h.size,h.gap,h.width,h.range,h.spread,
  h.volume.trans (by norm_num),h.variation,h.close67⟩

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

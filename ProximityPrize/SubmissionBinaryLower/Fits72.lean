import ProximityPrize.SubmissionBinaryLower.CapsBilling65

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

/-- Bounds used in both the stationary analysis and the moving prices. -/
structure Fits72 (x:ℕ→ℚ) (z:ℚ):Prop where
 low:x 4+x 5≤19000
 high:x 6≤19800
 den:198100≤z
 area:x 4+x 5+x 6≤23300
 size:4*x 1+5*(x 4+x 5)≤1048577+z
 gap:x 1+(x 4+x 5)≤104100+z
 width:2*x 1+4*(x 4+x 5)<3*z+18000
 range:x 1+3*(x 4+x 5)≤343800
 spread:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4350000+8*x 6
 volume:2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5≤139500
 variation:2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<4*x 6+9*x 6/10
 close67:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4194303+8*x 6 ∨
  8*(x 1+x 4+x 5)+6*(x 8-z)+6*(x 4+x 5)+6*x 14+8*(x 15-2*x 19)≤3145727+6*x 6

theorem Fits60.relax72 {x:ℕ→ℚ} {z:ℚ} (h:Fits60 x z) (v:0≤x 6) : Fits72 x z :=
 ⟨h.low,h.high,by linarith only [h.den],h.area,h.size,by linarith only [h.gap],by linarith only [h.width],h.range,
  by linarith only [h.spread],by linarith only [h.volume],by linarith only [h.variation,v],h.close67⟩

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

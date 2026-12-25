import ProximityPrize.SubmissionBinaryLower.Fits60
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
structure Fits65 (x:ℕ→ℚ) (z:ℚ):Prop where
 low:x 4+x 5≤18600
 high:x 6≤18150
 den:212890≤z
 area:x 4+x 5+x 6≤22832
 size:4*x 1+5*(x 4+x 5)≤1048577+z
 gap:x 1+(x 4+x 5)≤87400+z
 width:2*x 1+4*(x 4+x 5)<3*z
 range:x 1+3*(x 4+x 5)≤345000
 spread:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4194303+8*x 6
 volume:2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5≤117000
 variation:2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<4*x 6

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

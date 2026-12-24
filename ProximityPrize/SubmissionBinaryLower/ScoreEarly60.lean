import ProximityPrize.SubmissionBinaryLower.Strong53

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 2000000
set_option maxRecDepth 6400
theorem early60 {x:ℕ→ℚ} {z back:ℚ} (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
 (a:Early53 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)):False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨mn,⟨cut,h⟩|⟨cut,h⟩⟩:=a
 ·linarith only[b.p11,b.n1,b.n0,mn,b.p9,short41b,b.p16,b.p10,h,b.p17,b.n3,b.r0,b.p14,b.p15]
 linarith only[short41b,h,b.n3,b.p9,mn,b.n1,b.p8,b.p14,cut,b.p15,b.p10,b.p11,b.n0]

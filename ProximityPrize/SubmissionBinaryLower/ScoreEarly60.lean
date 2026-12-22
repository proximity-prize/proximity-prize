import ProximityPrize.SubmissionBinaryLower.Strong53

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 8000000
set_option maxRecDepth 6400
theorem early60 {x:ℕ→ℚ} {z back:ℚ} (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
 (a:Early53 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)):False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨mn,⟨cut,h⟩|⟨cut,h⟩⟩:=a
 all_goals linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.r0,b.r1,b.r2,b.r3,ri,le,mn,cut,h]

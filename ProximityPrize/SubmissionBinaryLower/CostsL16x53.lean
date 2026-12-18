import ProximityPrize.SubmissionBinaryLower.Normal53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 9500000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
theorem caps16x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowI x) (le:lossE x) (w:Early53 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 rcases w with ⟨mn,⟨cut,guard⟩|⟨cut,guard⟩⟩
 ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.p17,b.short39,b.cor,b.bn,b.dn,b.tn,b.un,b.r0,ri,mn,guard,c.f22,b.r6]
 ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.p17,b.short39,b.cor,b.bn,b.dn,b.tn,b.un,b.r0,ri,mn,guard,c.f22,b.r6]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

import ProximityPrize.SubmissionBinaryLower.LongDueShort70
import ProximityPrize.SubmissionBinaryLower.LongDueArc70
import ProximityPrize.SubmissionBinaryLower.LongDueLow70
import ProximityPrize.SubmissionBinaryLower.LongDueDeep70
import ProximityPrize.SubmissionBinaryLower.LongDueWide70
import ProximityPrize.SubmissionBinaryLower.LongDueBroad70
import ProximityPrize.SubmissionBinaryLower.LLBill69
import ProximityPrize.SubmissionBinaryLower.Bare69
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem LLFit69Narrow {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard72 x z)
 {cash:ℚ} (pay:LLNarrow70 x z 0 0 0 cash) : FitsBare69 x z := by
 obtain ⟨ye,ll,_⟩:=pay
 unfold yDegree at ye
 unfold qDegree uDegree yDegree at ll
 have div:=cut_disjunction base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.Predicate0 at n0;unfold terminalSmall.Predicate1 at n1;unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8;unfold terminalSmall.Predicate9 at p9;unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11;unfold terminalSmall.Predicate12 at p12;unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14;unfold terminalSmall.Predicate15 at p15;unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 unfold sRow qDegree at s
 rcases div with cc|⟨c,p,bb⟩
 ·refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·have margin : x 4+x 5 + (29008450/1817 : ℚ) ≤ 19000 := by
    linarith only [n0, n3, p8, p9, p10, p11, p14, p15, p17, gate.short41b, ye, ll]
   linarith only [margin]
  ·have margin : x 6 + (71873500/4187 : ℚ) ≤ 19800 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, p17, gate.short41b, ye, ll]
   linarith only [margin]
  ·linarith only [n0, n1, n3, p8, p9, p10, p11, p14, p15, p17, gate.crossFour68, ye, ll]
  ·linarith only [n0, n3, p8, p9, p10, p11, p14, p15, p17, gate.short41b, ye, ll]
  ·linarith only [n0, n1, n3, p8, p9, p10, p11, p14, p15, p17, gate.crossFour68, ye, ll]
  ·linarith only [n0, n1, n3, p8, p9, p10, p11, p14, p15, p17, gate.crossFour68, ye, ll]
  ·linarith only [n0, n1, n3, p8, p9, p10, p11, p14, p15, p17, gate.crossFour68, ye, ll]
  ·have margin : x 1+3*(x 4+x 5) + (43733087/1817 : ℚ) ≤ 343800 := by
    linarith only [n0, n3, p8, p9, p10, p11, p14, p15, p17, gate.short41b, ye, ll]
   linarith only [margin]
  ·linarith only [n0, n1, n3, p9, p10, p11, p13, p14, p15, p16, p17, gate.crossFour68, ye, ll, cc]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (280801992/1817 : ℚ) ≤ 163308 := by
    linarith only [n0, n3, p9, p10, p11, p13, p15, p16, p17, odd, gate.short41b, ye, ll, cc]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (382060711/4187 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, p17, gate.short41b, ye, ll]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, n1, n3, p9, p10, p11, p13, p14, p15, p16, p17, gate.crossFour68, ye, ll, cc]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·have margin : x 4+x 5 + (29315350/1817 : ℚ) ≤ 19000 := by
    linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.short41b, ye, ll, c, p, bb]
   linarith only [margin]
  ·have margin : x 6 + (72487300/4187 : ℚ) ≤ 19800 := by
    linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.short41b, ye, ll, c, p, bb]
   linarith only [margin]
  ·linarith only [n0, n1, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, ye, ll, c, p, bb]
  ·linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.short41b, ye, ll, c, p, bb]
  ·linarith only [n0, n1, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, ye, ll, c, p, bb]
  ·linarith only [n0, n1, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, ye, ll, c, p, bb]
  ·linarith only [n0, n1, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, ye, ll, c, p, bb]
  ·have margin : x 1+3*(x 4+x 5) + (44260955/1817 : ℚ) ≤ 343800 := by
    linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.short41b, ye, ll, c, p, bb]
   linarith only [margin]
  ·linarith only [n0, n1, n3, p9, p11, p12, p13, p14, p16, gate.crossFour68, ye, ll, c, p, bb]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (3708498643733/24044898 : ℚ) ≤ 163308 := by
    linarith only [base.hz, n0, n3, p11, p12, p13, p14, p16, p17, gate.short41b, gate.crossFour68, ye, ll, c, bb]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (770465045/8374 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, gate.short41b, ye, ll, c, p, bb]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, n1, n3, p9, p11, p12, p13, p14, p16, gate.crossFour68, ye, ll, c, p, bb]

theorem LLFit69 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard72 x z)
 {cash:ℚ} (pay:LLBill69 x z 0 0 0 cash) : FitsBare69 x z := by
 rcases pay with pay|pay|pay|pay|pay|pay|pay
 ·exact LLFit69Narrow base gate pay
 ·exact LLFit69Short base gate pay
 ·exact LLFit69Arc base gate pay
 ·exact LLFit69Low base gate pay
 ·exact LLFit69Deep base gate pay
 ·exact LLFit69Wide base gate pay
 ·exact LLFit69Broad base gate pay
end ProximityPrize.SubmissionBinaryLower.T60

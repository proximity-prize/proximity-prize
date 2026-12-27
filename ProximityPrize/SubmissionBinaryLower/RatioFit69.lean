import ProximityPrize.SubmissionBinaryLower.RatioBill69
import ProximityPrize.SubmissionBinaryLower.Bare69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem RatioFit69 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:RatioBill69 x z 0 0 0) : FitsBare69 x z := by
 obtain ⟨ba,bbt,bc,bd,be,sp,_⟩:=pay
 unfold qDegree uDegree yDegree at ba bbt bc bd be sp
 have div:=cut_disjunction base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.Predicate0 at n0;unfold terminalSmall.Predicate1 at n1;unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8;unfold terminalSmall.Predicate9 at p9;unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11;unfold terminalSmall.Predicate12 at p12;unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14;unfold terminalSmall.Predicate15 at p15;unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,ba,bbt,bc,be,bd]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.short41b,bbt,bc,be,bd]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross15,ba,be,bd]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,ba,bbt,bc,be,bd]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.cross15,ba,bbt,bc,be,bd]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross15,ba,be,bd]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross15,ba,be,bd]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,ba,bbt,bc,be,bd]
 ·rcases div with cc|⟨c,p,bb⟩
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,cc,gate.cross15,ba,bbt,be,bd]
  unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  linarith only[n0,n1,p9,p11,p12,p13,p14,p16,gate.short41b,gate.cross15,c,p,bb,ba,bc,be,bd]
 ·rcases div with cc|⟨c,p,bb⟩
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,p17,cc,gate.short41b,ba,bbt,be,bd]
  unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  linarith only[n0,n1,p9,p11,p12,p13,p14,p16,gate.short41b,c,p,bb,ba,bc,be,bd]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,ba,bbt,bc,sp,le_max_right (0:ℚ) (max (x 6) (x 23)),le_max_right (x 6) (x 23)]
 ·left;rcases div with cc|⟨c,p,bb⟩
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,cc,gate.cross15,ba,bbt,be,bd]
  unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  linarith only[n0,n1,p9,p11,p12,p13,p14,p16,gate.short41b,gate.cross15,c,p,bb,ba,bc,be,bd]
end ProximityPrize.SubmissionBinaryLower.T60
